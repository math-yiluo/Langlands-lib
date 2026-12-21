import Langlands.Endoscopy.Weighted.RootOrbitChange

/-! # Geometric points of the orbit torus as reciprocal tuples -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted.RootOrbitUnits.OrbitTorus
open GroupScheme GroupScheme.TorusPointsTensorGalois EquivariantCharacterValueDescent
open _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj

variable {F L K : Type} [Field F] [NormedField L] [Field K] [Algebra F L] [Algebra F K]
  {τ : Gal(L/F)} (hτ : Function.Involutive τ) (g : Gauge τ K) (S : OrbitTorus τ K)
  [FiniteDimensional F L]
local notation "I" => L →ₐ[F] K
local notation "X" => characterLattice (baseChanged F K S.torus)
local notation "A" => affinePoints S.torus.toGrp (CommAlgCat.of F K)

private theorem expand (m : signedLattice τ K) :
    (∑ i, if i ∈ g.pos then m.val i • generator τ hτ i else 0) = m := by
  let n := ∑ i, if i ∈ g.pos then m.val i • generator τ hτ i else 0
  have he (j : I) (hj : j ∈ g.pos) : n.val j = m.val j := by
    unfold n
    rw [Submodule.coe_sum, Finset.sum_apply, Fintype.sum_eq_single j]
    · have hn : j ≠ j.comp τ.toAlgHom := fun h => (g.flip j).mp (h ▸ hj) hj
      simp [hj, generator, hn]
    · intro i hi
      by_cases h : i ∈ g.pos
      · have hn : j ≠ i.comp τ.toAlgHom := fun e => (g.flip i).mp (e ▸ hj) h
        simp [h, generator, Ne.symm hi, hn]
      · simp [h]
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ g.pos
  · exact he i hi
  have h := he (i.comp τ.toAlgHom) ((g.flip i).mpr hi)
  rw [n.property, m.property] at h
  exact neg_injective h

/-- The character values of the point attached to a reciprocal tuple. -/
def tupleValues (g : Gauge τ K) (x : normOne τ K) : X →+ Additive Kˣ where
  toFun χ := ∑ i, if i ∈ g.pos then (S.chars.symm χ).val i • Additive.ofMul (coord x.val i) else 0
  map_zero' := by simp
  map_add' χ ψ := by
    simp only [map_add, Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · exact add_smul ((S.chars.symm χ).val i) ((S.chars.symm ψ).val i) (Additive.ofMul (coord x.val i))
    · exact (zero_add _).symm

theorem tupleValues_generator (x : normOne τ K) (j : I) :
    S.tupleValues g x (S.chars (generator τ hτ j)) = Additive.ofMul (coord x.val j) := by
  have he (i : I) (hi : i ∈ g.pos) :
      S.tupleValues g x (S.chars (generator τ hτ i)) = Additive.ofMul (coord x.val i) := by
    simp only [tupleValues, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.symm_apply_apply]
    rw [Fintype.sum_eq_single i]
    · have hn : i ≠ i.comp τ.toAlgHom := fun h => (g.flip i).mp (h ▸ hi) hi
      simp [hi, generator, hn]
    · intro k hk
      by_cases h : k ∈ g.pos
      · have hn : k ≠ i.comp τ.toAlgHom := fun e => (g.flip i).mp (e ▸ h) hi
        simp [h, generator, hk, hn]
      · simp [h]
  by_cases hj : j ∈ g.pos
  · exact he j hj
  have h := he (j.comp τ.toAlgHom) ((g.flip j).mpr hj)
  have ht : coord x.val (j.comp τ.toAlgHom) * coord x.val j = 1 :=
    congrArg (fun y => coord y j) x.property
  rw [generator_neg, map_neg, map_neg, eq_inv_of_mul_eq_one_left ht] at h
  exact neg_injective h

variable [IsSepClosure F K]

include g in
theorem points_bijective : Function.Bijective (S.points hτ) := by
  let β : Lie.AffinePoints (baseChanged F K S.torus).toGrp K ≃* A :=
    Lie.affineBaseChangeEquiv F K S.torus.toGrp K
  let ev (x : A) := (Units.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.toMonoidHom).comp
    (characterLattice.pointCharacters (baseChanged F K S.torus) _ (β.symm x))
  let val (x : A) : X →+ Additive Kˣ :=
    { toFun := fun χ => Additive.ofMul (S.value χ x)
      map_zero' := congrArg Additive.ofMul (map_one (ev x))
      map_add' χ ψ := congrArg Additive.ofMul
        (map_mul (ev x) (Multiplicative.ofAdd χ) (Multiplicative.ofAdd ψ)) }
  constructor
  · intro x y h
    have hv : val x = val y := by
      apply AddMonoidHom.ext
      intro χ
      obtain ⟨m, rfl⟩ := S.chars.surjective χ
      rw [← expand hτ g m, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have he : val x (S.chars (generator τ hτ i)) = val y (S.chars (generator τ hτ i)) :=
        congrArg (fun t => Additive.ofMul (coord t.val i)) h
      split <;> simp [he]
    apply β.symm.injective
    apply eq_of_characterValue_eq S.split
    intro χ
    exact congrArg Additive.toMul (DFunLike.congr_fun hv χ)
  · intro x
    obtain ⟨t, ht⟩ := exists_characterValue_eq S.split (S.tupleValues g x)
    refine ⟨β t, Subtype.ext (coord.injective (funext fun i => ?_))⟩
    change Lie.characterValue (S.chars (generator τ hτ i)) (β.symm (β t)) = _
    exact (congrArg (Lie.characterValue (S.chars (generator τ hτ i))) (β.symm_apply_apply t)).trans
      ((ht _).trans (congrArg Additive.toMul (S.tupleValues_generator hτ g x i)))

/-- The Galois-equivariant identification with the geometric norm kernel. -/
def pointEquiv (hτ : Function.Involutive τ) (g : Gauge τ K) : A ≃* normOne τ K :=
  MulEquiv.ofBijective (S.points hτ) (S.points_bijective hτ g)

theorem pointEquiv_symm_action (σ : Gal(K/F)) (x : normOne τ K) :
    (S.pointEquiv hτ g).symm (σ • x) = σ • (S.pointEquiv hτ g).symm x := by
  apply (S.pointEquiv hτ g).injective
  rw [MulEquiv.apply_symm_apply]
  exact (S.points_action hτ σ ((S.pointEquiv hτ g).symm x)).trans
    (congrArg (σ • ·) ((S.pointEquiv hτ g).apply_symm_apply x)) |>.symm

end Langlands.Endoscopy.Weighted.RootOrbitUnits.OrbitTorus
