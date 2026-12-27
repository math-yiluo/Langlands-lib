import Langlands.Endoscopy.Tempered.CommonCellStatement
import Langlands.Endoscopy.Tempered.OrdinaryLine
import Langlands.Endoscopy.Tempered.SignedPlaceAction

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open GenericIntertwining Whittaker InducedWhittaker FiniteLocal JacquetTest
open MeasureTheory GenericIntertwining.OpenCell
open scoped Classical

universe u v w i g r o a j t q f k

namespace CellEquations

/-- Interpolate the values on a basis of the inducing functionals. A
family of sections recovering this basis detects every functional on
the induction once the two spaces have the same finite dimension. -/
private theorem detect {V : Type*} [AddCommGroup V] [Module ℂ V]
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    {L : Submodule ℂ (Module.Dual ℂ V)} {W : Submodule ℂ (Module.Dual ℂ X)}
    [FiniteDimensional ℂ L] (e : W ≃ₗ[ℂ] L) {I : Type*} (b : Module.Basis I ℂ L)
    (A : I → W) (T : X → X) (stable : ∀ ℓ : W, ∃ m : W, ∀ x, m.val x = ℓ.val (T x))
    (test : ∀ v : V, ∃ x : X, ∀ i, (A i).val x = (b i).val v ∧ (A i).val (T x) = (b i).val v)
    (ℓ : W) (x : X) : ℓ.val (T x) = ℓ.val x := by
  let Φ := b.constr ℂ A
  choose f hf using test
  have read (v : V) (ω : L) : (Φ ω).val (f v) = ω.val v := by
    have h : ((Module.Dual.eval ℂ X (f v)).comp W.subtype).comp Φ =
        (Module.Dual.eval ℂ V v).comp L.subtype := by
      apply b.ext
      intro i
      change (Φ (b i)).val (f v) = (b i).val v
      rw [show Φ (b i) = A i from b.constr_basis ℂ A i]
      exact (hf v i).1
    exact LinearMap.congr_fun h ω
  have hi : Function.Injective Φ := by
    intro a c h
    refine Subtype.ext (LinearMap.ext fun v => ?_)
    rw [← read v a, ← read v c, h]
  have := Module.Finite.equiv e.symm
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq.symm).mp hi
  obtain ⟨ω, rfl⟩ := hs ℓ
  obtain ⟨m, hm⟩ := stable (Φ ω)
  obtain ⟨η, rfl⟩ := hs m
  have eq : η = ω := by
    refine Subtype.ext (LinearMap.ext fun v => ?_)
    rw [← read v η, hm]
    have h : ((Module.Dual.eval ℂ X (T (f v))).comp W.subtype).comp Φ =
        (Module.Dual.eval ℂ V v).comp L.subtype := by
      apply b.ext
      intro i
      change (Φ (b i)).val (T (f v)) = (b i).val v
      rw [show Φ (b i) = A i from b.constr_basis ℂ A i]
      exact (hf v i).2
    exact LinearMap.congr_fun h ω
  subst η
  exact (hm x).symm

section Test
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    {U : Subgroup G} {χ : U →* ℂˣ} {C : JacquetCell U} {D : Parabolic G}
    {τ τ' : Representation ℂ D.M V}

private theorem simultaneous {I : Type*} [Fintype I] [Nonempty I]
    (ω : I → Module.Dual ℂ V) (Λ : I → functionals U χ (D.ind τ))
    (Λ' : I → functionals U χ (D.ind τ'))
    (hΛ : ∀ i, ∃ K : Subgroup G, C.long ∈ K ∧ IsOpen (K : Set G) ∧
      Values C χ D τ (ω i) (Λ i) K)
    (hΛ' : ∀ i, JacquetValue C χ D τ' (ω i) (Λ' i))
    (E : τ.Equiv τ') (hw : ∀ i, (ω i).comp E.toLinearMap = ω i)
    (hs : IsSmooth (τ.comp D.split.projection)) (hp : IsClosed (D.P : Set G))
    (hd : IsClosed (C.domain : Set G))
    (hc : Topology.IsOpenEmbedding (OpenCell.cellMap D.P C.domain C.long))
    (hk : IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain)) (v : V) :
    ∃ f : D.sections τ, ∀ i, (Λ' i).val (D.map E f) = ω i v ∧ (Λ i).val f = ω i v := by
  choose K hl ho hv using hΛ
  choose K' hl' ho' hcompact hiw hv' using fun i => values_of_continuation (hΛ' i)
  let M : Subgroup G := ⨅ i, K i ⊓ K' i
  have hM : IsOpen (M : Set G) := by
    have eq : (M : Set G) = ⋂ i, ((K i : Set G) ∩ (K' i : Set G)) := by
      ext x
      simp only [M, Subgroup.mem_iInf, Subgroup.mem_inf, Set.mem_iInter, Set.mem_inter_iff,
        SetLike.mem_coe]
    rw [eq]
    exact isOpen_iInter_of_finite fun i => (ho i).inter (ho' i)
  let N : Subgroup C.domain := M.subgroupOf C.domain ⊓ (χ.comp (Subgroup.inclusion C.le)).ker
  have hN : IsOpen (N : Set C.domain) := (hM.preimage continuous_subtype_val).inter hk
  have hsub (i : I) (n : C.domain) (hn : n ∈ N) : (n : G) ∈ K i ⊓ K' i :=
    (iInf_le (fun i => K i ⊓ K' i) i : M ≤ K i ⊓ K' i) hn.1
  let i₀ : I := Classical.arbitrary I
  have hcN : IsCompact (N : Set C.domain) := by
    have hcl : IsClosed (N : Set C.domain) := (⟨N, hN⟩ : OpenSubgroup C.domain).isClosed
    exact (hd.isClosedEmbedding_subtypeVal.isCompact_preimage (hcompact i₀)).of_isClosed_subset hcl
      fun n h => (hsub i₀ n h).2
  let := C.haar
  have hfin : C.μ (N : Set C.domain) ≠ ⊤ := hcN.measure_lt_top.ne
  let a := C.μ.real (N : Set C.domain)
  have hpos : a ≠ 0 := by
    unfold a
    rw [Measure.real, ENNReal.toReal_ne_zero]
    exact ⟨hN.measure_ne_zero C.μ ⟨1, N.one_mem⟩, hfin⟩
  obtain ⟨f, hf, _⟩ := testSection (H := ⊤) (K' i₀) (hcompact i₀) (hiw i₀) hp hc
    (Subgroup.mem_top _) le_top hs N hN hcN v
  refine ⟨(a : ℂ)⁻¹ • f, fun i => ?_⟩
  have he : (Λ i).val f = a • ω i v :=
    hv i N v f hN.measurableSet hfin (fun n h => (K i).mul_mem ((K i).inv_mem (hl i))
      (hsub i n h).1) (fun n h => h.2) hf
  have he' : (Λ' i).val (D.map E f) = a • ω i v := by
    have heq : ω i (E v) = ω i v := LinearMap.congr_fun (hw i) v
    rw [← heq]
    refine hv' i N (E v) _ hN.measurableSet hfin (fun n h => (K' i).mul_mem
      ((K' i).inv_mem (hl' i)) (hsub i n h).2) (fun n h => h.2) ?_
    intro n
    rw [Parabolic.map_eval, hf]
    split_ifs <;> simp
  rw [map_smul, map_smul, map_smul, he', he, Complex.real_smul, smul_eq_mul,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hpos)]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 800000 in
/-- A comparison after precomposition by a map preserving the Whittaker
space. The source need only satisfy the local evaluation formula. -/
theorem fixes_after {w : Lift D D} {T : (D.ind τ).IntertwiningMap (D.ind (w.act τ))}
    {L : Submodule ℂ (Module.Dual ℂ V)} [FiniteDimensional ℂ L]
    (R : D.sections τ → D.sections τ)
    (stable : ∀ ℓ : functionals U χ (D.ind τ), ∃ m : functionals U χ (D.ind τ),
      ∀ x, m.val x = ℓ.val (R x))
    (hs : IsSmooth (τ.comp D.split.projection)) (hp : IsClosed (D.P : Set G))
    (hd : IsClosed (C.domain : Set G))
    (hc : Topology.IsOpenEmbedding (OpenCell.cellMap D.P C.domain C.long))
    (hk : IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain))
    (hω : ∀ ω : L, ω.val ≠ 0 → ∃ (Λ : functionals U χ (D.ind τ))
      (Λ' : functionals U χ (D.ind (w.act τ))),
      (∃ K : Subgroup G, C.long ∈ K ∧ IsOpen (K : Set G) ∧ Values C χ D τ ω.val Λ K) ∧
      JacquetValue C χ D (w.act τ) ω.val Λ' ∧ ∀ y, Λ'.val (T (R y)) = Λ.val y)
    (e : functionals U χ (D.ind τ) ≃ₗ[ℂ] L)
    (E : (w.act τ).Equiv τ) (hw : ∀ ω : L, ω.val.comp E.toLinearMap = ω.val)
    (ℓ : functionals U χ (D.ind τ)) (x) : ℓ.val (w.selfMap τ T E (R x)) = ℓ.val x := by
  by_cases hn : Nontrivial L
  case neg =>
    have hs := not_nontrivial_iff_subsingleton.mp hn
    rw [e.injective (Subsingleton.elim (e ℓ) (e 0))]
    rfl
  let I := Fin (Module.finrank ℂ L)
  have : Nonempty I := ⟨⟨0, Module.finrank_pos⟩⟩
  let b := Module.finBasis ℂ L
  have hb (i : I) : (b i).val ≠ 0 := fun he => b.ne_zero i (Subtype.ext he)
  choose Λ Λ' hΛ hΛ' he using fun i : I => hω (b i) (hb i)
  have hw' (i : I) : (b i).val.comp E.symm.toLinearMap = (b i).val := by
    ext v
    have ha : (b i).val (E (E.symm v)) = (b i).val (E.symm v) :=
      LinearMap.congr_fun (hw (b i)) (E.symm v)
    rw [E.apply_symm_apply] at ha
    exact ha.symm
  let A := fun i : I => functionalsComap (D.map E.symm) (Λ' i)
  refine detect e b A (fun y => w.selfMap τ T E (R y))
    (fun m => stable (functionalsComap (w.selfMap τ T E) m)) ?_ ℓ x
  intro v
  obtain ⟨f, hf⟩ := simultaneous (fun i => (b i).val) Λ Λ' hΛ hΛ' E.symm hw'
    hs hp hd hc hk v
  refine ⟨f, fun i => ⟨(hf i).1, ?_⟩⟩
  have hmap : D.map E.symm (w.selfMap τ T E (R f)) = T (R f) := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact E.symm_apply_apply (D.eval (w.act τ) (T (R f)) g)
  change (Λ' i).val (D.map E.symm (w.selfMap τ T E (R f))) = _
  rw [hmap]
  exact (he i f).trans (hf i).2

/-- Invariance for any finite Whittaker dimension when all the inducing
functionals have the comparison on the same Jacquet cell. -/
theorem fixes {w : Lift D D} {T : (D.ind τ).IntertwiningMap (D.ind (w.act τ))}
    {L : Submodule ℂ (Module.Dual ℂ V)} [FiniteDimensional ℂ L]
    (h : CellEquations U χ D w τ T L) (e : functionals U χ (D.ind τ) ≃ₗ[ℂ] L)
    (E : (w.act τ).Equiv τ) (hw : ∀ ω : L, ω.val.comp E.toLinearMap = ω.val)
    (ℓ : functionals U χ (D.ind τ)) (x) : ℓ.val (w.selfMap τ T E x) = ℓ.val x := by
  obtain ⟨hs,hp,C,hd,hc,hk,hω⟩ := h
  refine fixes_after (C := C) (T := T) id (fun m => ⟨m, fun _ => rfl⟩)
    hs hp hd hc hk ?_ e E hw ℓ x
  intro ω hn
  obtain ⟨Λ, Λ', hΛ, hΛ', he⟩ := hω ω hn
  obtain ⟨K, hl, ho, -, -, hv⟩ := values_of_continuation hΛ
  exact ⟨Λ, Λ', ⟨K, hl, ho, hv⟩, hΛ', fun y => LinearMap.congr_fun he y⟩

end Test
end CellEquations

namespace TablePlace.SignedSource
variable {P : TablePlace.{u,v,w,i,g,r,o,a}} [NonarchimedeanGroup (P.B.group P.x).X]
    {S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k}}
    {U : Subgroup (P.B.group P.x).X} {χ : U →* ℂˣ}

set_option maxHeartbeats 2000000 in
theorem fullHeredity (S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k})
    (cells : Cells P.parabolic (model P).project (model P).half U χ (S.A.prod S.N₀)
      (character S.α S.ξ))
    (hs : ∀ b, IsSmooth ((P.inducingAt b).comp (model P).project))
    (hfin : ∀ b, FiniteDimensional ℂ (functionals S.N₀ S.ξ (residualPart P b)))
    (c : P.p.Class) :
    let L := functionals (S.A.prod S.N₀) (character S.α S.ξ) (P.R.linear.inducing P.p c)
    FiniteDimensional ℂ L ∧ Nonempty (functionals U χ (P.R.ind P.p c) ≃ₗ[ℂ] L) := by
  obtain ⟨_, b, rfl⟩ := c
  obtain ⟨_, _, _, dim⟩ := signedBlockLines P.p P.R.linear S.proper S.θ S.sources S.N S.ψ S.coords
  have hd := dim S.A S.α S.axis S.projects
  let e := (slice (β := S.ξ) (residualPart P b) hd).some
  have := hfin b
  exact ⟨Module.Finite.equiv e.symm, Cells.equiv (G := (P.B.group P.x).X)
    (M := P.R.linear.Levi P.p) (P := P.parabolic) (q := (model P).project)
    (δ := (model P).half) (U := U) (χ := χ) (N := S.A.prod S.N₀) (ψ := character S.α S.ξ)
    cells (P.inducingAt b) (hs b)⟩

end TablePlace.SignedSource

set_option maxHeartbeats 6500000 in
theorem commonCell : CommonCellStatement.{u,v,w,i,g,r,o,a,j,t,q,f,k} := by
  intro P _ S U χ h c ℓ y
  by_cases hn : Nontrivial (functionals U χ (P.R.ind P.p c))
  case neg =>
    have := not_nontrivial_iff_subsingleton.mp hn
    rw [Subsingleton.elim ℓ 0]
    rfl
  obtain ⟨hfin, e⟩ := S.fullHeredity h.1 h.2.1 h.2.2.1 c
  obtain ⟨Z, u, hu, hc⟩ := h.2.2.2 c hn
  obtain ⟨E, hE, hS⟩ := shiftedRealization P.R P.p P.z S.ε S.shift_sq c Z u hu
  let π := P.R.linear.inducing P.p c
  let F := (modelFunctionals Z.model U χ π).trans e.some
  let L := functionalsComap (Z.model.fromD (Z.model.rep_levi π)) ℓ
  refine (congrArg L.val (hS y).symm).trans (CellEquations.fixes hc F E ?_ L _)
  intro ω
  rw [hE]
  exact S.shiftedFix c ω

end Langlands.Endoscopy.Tempered
