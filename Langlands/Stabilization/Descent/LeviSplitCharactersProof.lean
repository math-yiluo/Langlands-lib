import Langlands.Stabilization.Descent.LeviSplitCharacters
import Langlands.Geometry.Building.Kottwitz.CentralTorusExactnessProof
import Langlands.Algebra.CoinvariantsNormTorsion
import Langlands.LinearAlgebra.RationalFiniteIndex

/-! # From central characters to the relative split lattice -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient Representation LinearAlgebra.RationalSpan

namespace LeviSplitCharacters

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

/-- Removing torsion on the right preserves the kernel up to multiples. -/
private theorem remove_torsion (i : X →ₗ[ℤ] Y) (p : Y →ₗ[ℤ] Z)
    (hi : Function.Injective i) (he : Function.Exact i p) (hp : Function.Surjective p)
    (ht : ∀ (n : ℕ) (x : X), n ≠ 0 → n • x = 0 → x = 0) :
    let T := Submodule.torsion ℤ Y
    let S := Submodule.torsion ℤ Z
    ∃ q : (Y ⧸ T) →ₗ[ℤ] (Z ⧸ S), (∀ y, q (T.mkQ y) = S.mkQ (p y)) ∧
      Function.Surjective q ∧ ∃ f : X →ₗ[ℤ] q.ker,
        (∀ x, (f x).val = T.mkQ (i x)) ∧ Function.Injective f ∧
        (∀ y : q.ker, ∃ n : ℕ, 0 < n ∧ n • y ∈ f.range) := by
  intro T S
  have hT : T ≤ S.comap p := by
    rintro y ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change (n : ℤ) • p y = 0
    rw [← map_smul, show (n : ℤ) • y = 0 from hn, map_zero]
  let q := T.mapQ S p hT
  have hq (x : X) : T.mkQ (i x) ∈ q.ker := by
    change S.mkQ (p (i x)) = 0
    rw [he.apply_apply_eq_zero, map_zero]
  let f := (T.mkQ.comp i).codRestrict q.ker hq
  refine ⟨q, fun _ => rfl, ?_, f, fun _ => rfl, ?_, ?_⟩
  · intro z
    obtain ⟨z, rfl⟩ := S.mkQ_surjective z
    obtain ⟨y, rfl⟩ := hp z
    exact ⟨T.mkQ y, rfl⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h : i x ∈ T := (Submodule.Quotient.mk_eq_zero T).mp (congrArg Subtype.val hx)
    obtain ⟨n, hn⟩ := h
    apply ht n.val.natAbs x (Int.natAbs_ne_zero.mpr (nonZeroDivisors.coe_ne_zero n))
    apply hi
    rw [map_nsmul, map_zero]
    exact natAbs_nsmul_eq_zero.mpr hn
  · intro y
    obtain ⟨b, hb⟩ := T.mkQ_surjective y.val
    have hz : S.mkQ (p b) = 0 := (congrArg q hb).trans y.property
    obtain ⟨n, hn⟩ := (Submodule.Quotient.mk_eq_zero S).mp hz
    have h : p (n.val.natAbs • b) = 0 := by
      rw [map_nsmul]
      exact natAbs_nsmul_eq_zero.mpr hn
    obtain ⟨x, hx⟩ := (he _).mp h
    refine ⟨n.val.natAbs, Int.natAbs_pos.mpr (nonZeroDivisors.coe_ne_zero n), x, ?_⟩
    apply Subtype.ext
    change T.mkQ (i x) = n.val.natAbs • y.val
    rw [hx, map_nsmul, hb]

/-- Linear equivalences intertwining two maps carry the kernel of one onto the
kernel of the other. -/
private theorem map_kernel {R T : Type*} [CommRing R] [AddCommGroup T]
    [Module R X] [Module R Y] [Module R Z] [Module R T]
    (f : X →ₗ[R] Z) (g : Y →ₗ[R] T) (e : X ≃ₗ[R] Y) (a : Z ≃ₗ[R] T)
    (h : ∀ x, g (e x) = a (f x)) : f.ker.map e.toLinearMap = g.ker := by
  have hk (x : X) : e x ∈ g.ker ↔ x ∈ f.ker := by
    rw [LinearMap.mem_ker, h, LinearEquiv.map_eq_zero_iff, LinearMap.mem_ker]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (hk x).mpr hx
  · intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, (hk x).mp hy, rfl⟩

/-- The map induced by `d` on the quotient by its kernel, as in `quotientDet`. -/
private def moving {U : Type*} [AddCommGroup U] [Module ℚ U] (d : U →ₗ[ℚ] U) :
    (U ⧸ d.ker) →ₗ[ℚ] (U ⧸ d.ker) :=
  d.ker.mapQ d.ker d (by
    intro x hx
    change d (d x) = 0
    rw [show d x = 0 from hx, map_zero])

/-- Conjugate rational maps have the same determinant on the quotients by their
kernels. -/
private theorem det_congr {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℚ U] [Module ℚ V] (u : U →ₗ[ℚ] U) (v : V →ₗ[ℚ] V)
    (e : U ≃ₗ[ℚ] V) (h : ∀ x, e (u x) = v (e x)) :
    LinearMap.det (moving u) = LinearMap.det (moving v) := by
  have hk := map_kernel u v e e (fun x => (h x).symm)
  let r := Submodule.Quotient.equiv _ _ e hk
  have hr (x : U ⧸ u.ker) : r (moving u x) = moving v (r x) := by
    obtain ⟨x, rfl⟩ := u.ker.mkQ_surjective x
    exact congrArg v.ker.mkQ (h x)
  rw [← LinearMap.det_conj (moving u) r]
  congr 1
  apply LinearMap.ext
  intro y
  change r (moving u (r.symm y)) = moving v y
  rw [hr, LinearEquiv.apply_symm_apply]

/-- An equivariant map that becomes bijective over `ℚ` preserves `quotientDet`. -/
private theorem det_change (θ : X ≃ₗ[ℤ] X) (σ : Y ≃ₗ[ℤ] Y) (f : X →ₗ[ℤ] Y)
    (hf : Function.Bijective (f.baseChange ℚ)) (h : ∀ x, f (θ x) = σ (f x)) :
    quotientDet ℚ θ = quotientDet ℚ σ := by
  have e : f.comp (1 - θ.toLinearMap) = (1 - σ.toLinearMap).comp f := by
    apply LinearMap.ext
    intro x
    change f (x - θ x) = f x - σ (f x)
    rw [map_sub, h]
  have e' := congrArg (LinearMap.baseChange ℚ) e
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at e'
  exact congrArg (fun a : ℚ => |a|) (det_congr ((1 - θ.toLinearMap).baseChange ℚ)
    ((1 - σ.toLinearMap).baseChange ℚ) (LinearEquiv.ofBijective _ hf)
    (fun x => DFunLike.congr_fun e' x))

/-- A representation of a compact group with open kernel acts through finitely many
operators. -/
private theorem finite_image {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (ρ : Representation ℤ G Y)
    (h : IsOpen (ρ.ker : Set G)) : (Set.range ρ).Finite := by
  let : Finite (G ⧸ ρ.ker) := ρ.ker.quotient_finite_of_isOpen h
  let τ := QuotientGroup.lift ρ.ker ρ (le_refl _)
  apply (Set.finite_range τ).subset
  rintro _ ⟨g, rfl⟩
  exact ⟨QuotientGroup.mk g, rfl⟩

end LeviSplitCharacters

open LeviSplitCharacters

/-- The permutation coinvariants give the rational relative kernel, with its twist. -/
theorem leviSplitCharacters : LeviSplitCharactersStatement := by
  intro W _ _ F _ _ L R a b D E A B X I _ _ ρ e i p hi he hp hρ hσ hb θ hθ hA
  have := Module.Finite.of_basis e
  have hf : Module.Finite ℤ (Coinvariants ρ) :=
    Module.Finite.of_surjective (Coinvariants.mk ρ) (Coinvariants.mk_surjective ρ)
  have ht : ∀ (n : ℕ) (x : Coinvariants ρ), n ≠ 0 → n • x = 0 → x = 0 :=
    fun _ _ hn hx => CoinvariantsNorm.eq_zero_of_smul_eq_zero_of_permuted ρ e hb hn hx
  have htf : Module.IsTorsionFree ℤ (Coinvariants ρ) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro n x hx
    by_cases hn : n = 0
    · exact Or.inl hn
    exact Or.inr (ht _ x (Int.natAbs_ne_zero.mpr hn) (natAbs_nsmul_eq_zero.mpr hx))
  refine ⟨Module.free_iff_isTorsionFree.mpr htf, hf, ?_⟩
  let j : IntertwiningMap ρ B.G.ρ := ⟨i, fun g => LinearMap.ext (hρ g)⟩
  let r : IntertwiningMap B.G.ρ A.G.ρ := ⟨p, fun g => LinearMap.ext (hσ g)⟩
  let m := Coinvariants.map ρ B.G.ρ j
  let t := Coinvariants.map B.G.ρ A.G.ρ r
  have hm : Function.Injective m :=
    CoinvariantsNorm.injective_of_finite_range ρ B.G.ρ i hi hρ
      (finite_image _ B.G.smooth) ht m (Coinvariants.map_mk j)
  obtain ⟨hs, hk⟩ := Coinvariants.rightExact_of_descent i p hσ
    m (Coinvariants.map_mk j) t (Coinvariants.map_mk r) hp (LinearMap.exact_iff.mp he)
  obtain ⟨q, hq, hsur, f, hfi, hinj, hmul⟩ :=
    remove_torsion m t hm (LinearMap.exact_iff.mpr hk) hs ht
  have hqp (z : B.G.M) : q (B.G.splitMap z) = A.G.splitMap (p z) :=
    (hq _).trans (congrArg (Submodule.torsion ℤ _).mkQ (Coinvariants.map_mk r z))
  have heq (y : B.G.splitLattice) : q (B.θ y) = A.θ (q y) := by
    obtain ⟨y, rfl⟩ := (Submodule.torsion ℤ (Coinvariants B.G.ρ)).mkQ_surjective y
    obtain ⟨z, rfl⟩ := Coinvariants.mk_surjective B.G.ρ y
    change q (B.θ (B.G.splitMap z)) = A.θ (q (B.G.splitMap z))
    rw [B.descends, hqp, hqp, hA]
  let u := B.θ.ofSubmodules _ _ (map_kernel q q B.θ A.θ heq)
  have hfx (x : X) : (f (Coinvariants.mk ρ x)).val = B.G.splitMap (i x) :=
    (hfi _).trans (congrArg (Submodule.torsion ℤ _).mkQ (Coinvariants.map_mk j x))
  have hfu (x : Coinvariants ρ) : f (θ x) = u (f x) := by
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective ρ x
    obtain ⟨y, hy⟩ := Coinvariants.mk_surjective ρ (θ (Coinvariants.mk ρ x))
    apply Subtype.ext
    change (f (θ (Coinvariants.mk ρ x))).val = B.θ (f (Coinvariants.mk ρ x)).val
    rw [← hy, hfx, hfx, hθ x y hy.symm]
  have hbij : Function.Bijective (f.baseChange ℚ) :=
    ⟨rationalization_injective f.toAddMonoidHom hinj,
      rationalization_surjective_of_multiples f.toAddMonoidHom hmul⟩
  exact ⟨q, hqp, hsur, heq, u, f, fun _ => rfl, hfx, hinj, hmul, hfu, hbij,
    det_change θ u f hbij hfu⟩

end Langlands.Stabilization.Descent
