import Langlands.Covering.KazhdanPatterson.KPLatticeTrace
import Langlands.Group.LieKolchin.CommonEigenvector
import Langlands.Representation.Smooth.CentralFiniteIndexOccurrence
import Langlands.Representation.CuspidalSupport.QuasicuspidalEmbeddingProof
import Langlands.Representation.LevelZero.Existence

/-! # A fixed irreducible constituent at a prescribed central lattice exponent -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Multiplicative Module.End CuspidalSupport.QuasicuspidalEmbedding
open scoped Classical

variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (K : Subgroup G) {r : ℕ}
local notation "e" => fun i : Fin r => ofAdd (Pi.single i 1 : Fin r → ℤ)

/-- The centre acts on the vectors fixed by any subgroup. -/
def kpCentreOnFixed : Subgroup.center G →* Module.End ℂ (fixedVectors ρ K) where
  toFun t := (ρ t.val).restrict (fun x hx k => by
    change ρ k.val (ρ t.val x) = _
    rw [← Module.End.mul_apply, ← map_mul, Subgroup.mem_center_iff.mp t.property k.val,
      map_mul, Module.End.mul_apply]
    exact congrArg (ρ t.val) (hx k))
  map_one' := by
    ext x
    change ρ 1 x.val = x.val
    rw [map_one, Module.End.one_apply]
  map_mul' s t := by
    ext x
    exact DFunLike.congr_fun (map_mul ρ s.val t.val) x.val

set_option maxHeartbeats 600000 in
/-- A nonzero generalized lattice weight contains a simultaneous eigenvector for
all central elements, with the prescribed normalized coordinate eigenvalues. -/
theorem exists_kpCentralEigenvector [FiniteDimensional ℂ (fixedVectors ρ K)]
    (L : Multiplicative (Fin r → ℤ) →* Module.End ℂ (fixedVectors ρ K))
    (t : Fin r → Subgroup.center G) (a : Fin r → ℂ)
    (ht : ∀ i, L ((e) i) = a i • kpCentreOnFixed ρ K (t i))
    (z : Fin r → ℂˣ) (hz : z ∈ kpLatticeExponents L) :
    ∃ (x : V) (χ : Subgroup.center G → ℂ), x ≠ 0 ∧ x ∈ fixedVectors ρ K ∧
      (∀ u, ρ u.val x = χ u • x) ∧ ∀ i, a i * χ (t i) = (z i : ℂ) := by
  let W : Submodule ℂ (fixedVectors ρ K) := ⨅ i, (L ((e) i)).maxGenEigenspace (z i : ℂ)
  rw [← Multiset.count_pos, count_kpLatticeExponents] at hz
  have hW : W ≠ ⊥ := fun h => hz.ne' (Submodule.finrank_eq_zero.mpr h)
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
  let C := kpCentreOnFixed ρ K
  have hc (s t) : Commute (C s) (C t) := by
    change C s * C t = C t * C s
    rw [← map_mul, ← map_mul]
    exact congrArg C (Subtype.ext (Subgroup.mem_center_iff.mp t.property s.val))
  have hcomm (i : Fin r) (s) : Commute (L ((e) i)) (C s) := by
    rw [ht]
    exact (hc (t i) s).smul_left _
  have hs (s) (x) (hx : x ∈ W) : C s x ∈ W := (Submodule.mem_iInf _).mpr fun i =>
    mapsTo_maxGenEigenspace_of_comm (hcomm i s) (z i) ((Submodule.mem_iInf _).mp hx i)
  let R := fun s => (C s).restrict (hs s)
  have hr (s t) : Commute (R s) (R t) := by
    change R s * R t = R t * R s
    apply LinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (hc s t).eq x.val)
  obtain ⟨x, hx, he⟩ := LieKolchin.exists_common_eigenvector R hr
  choose χ hχ using he
  have hx' : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  have hu (u) : C u x.val = χ u • x.val := congrArg Subtype.val (hχ u)
  refine ⟨x.val.val, χ, fun h => hx' (Subtype.ext h), x.val.property,
    fun u => congrArg Subtype.val (hu u), fun i => ?_⟩
  have hi : x.val ∈ (L ((e) i)).eigenspace (a i * χ (t i)) := by
    rw [mem_eigenspace_iff, ht, LinearMap.smul_apply, ← smul_smul]
    exact congrArg (a i • ·) (hu (t i))
  by_contra h
  have hd := (L ((e) i)).disjoint_genEigenspace h ⊤ ⊤
  exact hx' ((Submodule.disjoint_def.mp hd) x.val (eigenspace_le_maxGenEigenspace hi)
    ((Submodule.mem_iInf _).mp x.property i))

variable [TopologicalSpace G] [Finite (G ⧸ Subgroup.center G)]

set_option maxHeartbeats 700000 in
/-- If the centre has finite index, a fixed central eigenvector gives an irreducible
subrepresentation with a fixed vector and the same central scalars. -/
theorem exists_kpIrreducibleFixed (A : SmoothRep.{0,0,0} ℂ G)
    (χ : Subgroup.center G → ℂ) (x : A) (hx : x ≠ 0)
    (hk : x ∈ fixedVectors A.representation K)
    (he : ∀ u : Subgroup.center G, A.representation u.val x = χ u • x) :
    ∃ Q : SmoothRep.{0,0,0} ℂ G, Q.IsIrreducible ∧ Q.IsSubrepresentation A ∧
      fixedVectors Q.representation K ≠ ⊥ ∧
      ∀ (u : Subgroup.center G) (y : Q), Q.representation u.val y = χ u • y := by
  let S := LevelZero.orbitSpan A.representation x
  let W := A.subrepresentation S
  let v : W := ⟨x, LevelZero.mem_orbitSpan_self _ _⟩
  have hW (U : Subrepresentation W.representation) (hv : v ∈ U) : U = ⊤ := by
    have hle : S.toSubmodule ≤ U.toSubmodule.map S.toSubmodule.subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      exact ⟨_, U.apply_mem_toSubmodule g hv, rfl⟩
    apply SetLike.ext
    intro y
    refine ⟨fun _ => Submodule.mem_top, fun _ => ?_⟩
    obtain ⟨u, hu, hu'⟩ := hle y.property
    exact (show u = y from Subtype.ext hu') ▸ hu
  have : Nontrivial W := ⟨⟨v, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
  obtain ⟨U, hU⟩ := exists_isCoatom_subrepresentation W.representation {v}
    (fun N hN => hW N (hN v (Finset.mem_singleton_self v)))
  let Q := W.quotient U
  let q : W.representation.IntertwiningMap Q.representation := SmoothRep.hom (W.mkQ U)
  have hq : Function.Surjective q := W.mkQ_surjective U
  have hker : ∀ w, q w = 0 ↔ w ∈ U := fun _ => Submodule.Quotient.mk_eq_zero _
  have hχ (u : Subgroup.center G) (y : W) : W.representation u.val y = χ u • y := by
    apply Subtype.ext
    change A.representation u.val y.val = χ u • y.val
    have hl : S.toSubmodule ≤ LinearMap.ker (A.representation u.val - χ u • 1) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        sub_eq_zero, ← Module.End.mul_apply, ← map_mul, ← Subgroup.mem_center_iff.mp u.property g,
        map_mul, Module.End.mul_apply, he, map_smul]
    exact sub_eq_zero.mp (show A.representation u.val y.val - χ u • y.val = 0 from hl y.property)
  have hQ (u : Subgroup.center G) (y : Q) : Q.representation u.val y = χ u • y := by
    obtain ⟨w, rfl⟩ := hq y
    rw [← q.isIntertwining, hχ, map_smul]
  obtain ⟨j, hj⟩ := CentralFiniteIndex.exists_injective_of_surjective_of_central χ hχ hQ q hq
  let ι := SmoothRep.hom (A.subtype S)
  refine ⟨Q, isIrreducible_of_isCoatom q hq U hU hker,
    ⟨SmoothRep.ofHom (ι.comp j), (A.subtype_injective S).comp hj⟩,
    (Submodule.ne_bot_iff _).mpr ⟨q v, ?_, fun h => hU.1 (hW U ((hker v).mp h))⟩, hQ⟩
  intro k
  change Q.representation k.val (q v) = q v
  rw [← q.isIntertwining]
  exact congrArg q (Subtype.ext (hk k))

end Langlands.KazhdanPatterson
