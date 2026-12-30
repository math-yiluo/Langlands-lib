import Langlands.Stabilization.Descent.LeviParameterSum
import Langlands.Stabilization.Descent.LeviSplitCharactersProof
import Langlands.Stabilization.Descent.RelativeDeterminantProof
import Langlands.Stabilization.Descent.TorusParameterProof
import Langlands.Stabilization.Descent.EllipticParametersProof

/-! # Comparing the parameter sums by the moving determinant -/

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.Data Endoscopy.Parameter Multiplicative Representation

namespace LeviParameterFamily

variable {W : Type*} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
  {L R : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {b : W → ComplexGL R.n}
  {E : EndoscopicDatum R b} {B : GlobalData F E} {X : Type} [AddCommGroup X]
  {ρ : Representation ℤ Gal(AlgebraicClosure F/F) X} {i : X →ₗ[ℤ] B.G.M}
  {θ : Coinvariants ρ ≃ₗ[ℤ] Coinvariants ρ}
  {S : Set ((Multiplicative (Coinvariants ρ) →* ℂˣ) ⧸ (torusDifference θ).range)}
  {D : S → EndoscopicDatum L a} (c : LeviParameterFamily B ρ i θ S D)

private theorem ratio (y u : S) :
    (D u).s * (D y).s⁻¹ = c.ι (c.z u * (c.z y)⁻¹).val := by
  rw [c.representative u, c.representative y, Subgroup.coe_mul, Subgroup.coe_inv,
    map_mul, map_inv, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

include c in
private theorem separate (y u : S) (h : (D u).s * (D y).s⁻¹ ∈ fixedG L) : y = u := by
  rw [c.ratio] at h
  obtain ⟨t, ht, et⟩ := c.parameter y
  obtain ⟨r, hr, er⟩ := c.parameter u
  have he : r = t := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro m
    obtain ⟨x, hx⟩ := Coinvariants.mk_surjective ρ m.toAdd
    rw [show m = ofAdd (Coinvariants.mk ρ x) by rw [hx]; rfl, er, et]
    have h' := c.ambient _ h x
    rw [map_mul, map_inv, MonoidHom.mul_apply, MonoidHom.inv_apply] at h'
    exact mul_inv_eq_one.mp h'
  exact Subtype.ext (ht.symm.trans ((congrArg (torusParameter θ) he.symm).trans hr))

include c in
private theorem finite : S.Finite := by
  have hc (y u : S) : Commute (D y).s (D u).s := by
    rw [c.representative, c.representative]
    have hz : Commute (c.z y).val (c.z u).val :=
      Subgroup.mem_centralizer_iff.mp (c.z u).property.2 _ (c.z y).property.1
    exact ((hz.map c.ι).mul_right (c.commutes y).symm).mul_left
      ((c.commutes u).mul_right (Commute.refl _))
  apply (ellipticParameters D hc).2 c.A c.finiteAut _ c.separate
  intro y u w
  obtain ⟨g, hg, hw, h⟩ := c.lifts y w
  refine ⟨g, hg, hw, ?_⟩
  rw [c.ratio]
  exact h _ ((fixedG R).mul_mem (c.fixed u) ((fixedG R).inv_mem (c.fixed y)))

private theorem semisimple {Y Z : Type*} [AddCommGroup Y] [AddCommGroup Z]
    (a : Y ≃ₗ[ℤ] Y) (b : Z ≃ₗ[ℤ] Z) (f : Y →ₗ[ℤ] Z)
    (hi : Function.Injective f) (he : ∀ x, f (a x) = b (f x))
    (hb : let d := 1 - b.toLinearMap; ∀ x, d (d x) = 0 → d x = 0) :
    let d := 1 - a.toLinearMap
    ∀ x, d (d x) = 0 → d x = 0 := by
  intro d x hx
  have h (x : Y) : f (d x) = (1 - b.toLinearMap) (f x) := by
    change f (x - a x) = f x - b (f x)
    rw [map_sub, he]
  apply hi
  rw [h, map_zero]
  apply hb
  rw [← h, ← h, hx, map_zero]

private theorem compare {I : Type} [Finite I] (e : Module.Basis I ℤ X)
    (hi : Function.Injective i) (hρ : ∀ g x, i (ρ g x) = B.G.ρ g (i x))
    (he : ∀ g j, ∃ k, ρ g (e j) = e k)
    (hθ : ∀ x y, θ (Coinvariants.mk ρ x) = Coinvariants.mk ρ y →
      B.θ (B.G.splitMap (i x)) = B.G.splitMap (i y)) (y : S) :
    let d := 1 - θ.toLinearMap
    Module.Free ℤ (Coinvariants ρ) ∧ Module.Finite ℤ (Coinvariants ρ) ∧
      (∀ x, d (d x) = 0 → d x = 0) ∧
      iPrimeLevi (c.A y) B = quotientDet ℚ θ * iLevi (D y) E := by
  obtain ⟨hfree, hfg, q, -, hq, hqa, u, f, hu, -, hf, -, hfu, -, hd⟩ :=
    leviSplitCharacters (c.A y) B ρ e i (c.p y) hi (c.exact y) (c.surjective y)
      hρ (c.equivariant y) he θ hθ (c.descends y)
  have : Module.Finite ℤ B.G.splitLattice :=
    Module.Finite.of_surjective B.G.splitMap
      ((Submodule.torsion ℤ (Coinvariants B.G.ρ)).mkQ_surjective.comp (Coinvariants.mk_surjective _))
  have : Module.Free ℤ q.ker := Module.free_iff_isTorsionFree.mpr inferInstance
  obtain ⟨hs, -, -, -, hp⟩ := relativeDeterminant (c.A y) B u q.ker.subtype q
    (Submodule.subtype_injective _) (LinearMap.exact_subtype_ker_map q) hq hu hqa
  exact ⟨hfree, hfg, semisimple θ u f hf hfu hs, by rw [hd, hp]⟩

end LeviParameterFamily

/-- The fibre size is the determinant factor in the primed coefficient,
so the pullback sum with unprimed weights equals the original sum. -/
theorem leviParameterSum : LeviParameterSumStatement := by
  intro W _ _ F _ _ L R a b E B X I _ _ ρ e i hi hρ he θ hθ S D c π
  have hs := c.finite
  have hp (y : S) := c.compare e hi hρ he hθ y
  refine ⟨hs, ?_⟩
  by_cases h : Nonempty S
  · obtain ⟨y⟩ := h
    obtain ⟨hfree, hfg, hsemi, -⟩ := hp y
    obtain ⟨ht, hsum⟩ := (torusParameter_count θ hsemi).2.2.2 S hs
    refine ⟨ht, fun z => (hp z).2.2.2, ?_⟩
    intro f
    refine Eq.trans ?_ (hsum (fun z => (iLevi (D z) E : ℂ) * f z)).symm
    rw [mul_finsum]
    apply congrArg finsum
    funext z
    rw [(hp z).2.2.2, Rat.cast_mul, mul_assoc]
  · let : IsEmpty S := not_nonempty_iff.mp h
    let : IsEmpty ↥(π ⁻¹' S) := ⟨fun x => h ⟨⟨π x.val, x.property⟩⟩⟩
    exact ⟨Set.toFinite _, fun z => (hp z).2.2.2, fun f =>
      (finsum_of_isEmpty _).trans (finsum_of_isEmpty _).symm⟩

end Langlands.Stabilization.Descent
