import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8TowerInputs
import Langlands.GroupScheme.Rational.TypeE7MaximalTorusCocycleOrderProof
import Langlands.LinearAlgebra.E8Casimir

/-! # An exponent bound for cocycles of maximal tori in type `E₈` -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- For a maximal torus of a simply connected absolutely almost-simple group of type `E₈`
over a field of characteristic zero, the `60`-th power of every cocycle on a finite Galois
field cover is trivial. -/
def TypeE8MaximalTorusCocycleExponentStatement : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 8),
    IsSimplyConnected G → IsAbsolutelyAlmostSimple G →
    (∀ a b, d.cartan a b = CartanMatrix.E 8 (e a) (e b)) →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ G), IsMaximalTorus i →
    ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
      (τ : Cocycle T.toGrp (GaloisCocycle.cover K L)),
      (τ.map (CommGroupScheme.groupHom ((60 : ℕ) • 𝟙 T))).IsTrivial

open TypeE7MaximalTorusCocycleOrder in
/-- Multiplication by `60` on the maximal torus factors through an induced torus,
via the scalar Casimir identity on the character lattice. -/
theorem typeE8MaximalTorusCocycleExponent : TypeE8MaximalTorusCocycleExponentStatement.{u} := by
  intro K _ _ G _ _ d e hsc _ hcartan T i hi L _ _ _ _ τ
  classical
  have hG : IsConnectedReductive G := d.isSemisimple.isConnectedReductive
  obtain ⟨E, _, _, hfin, hgal, hsplit⟩ := torusFiniteGaloisSplitting K T.toGrp hi.1
  let d' := GaloisPinningData.ofSplittingField hG T i hi E hsplit
  -- Compare the two root data over the separable closure.
  let ι : E →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let : Algebra E (SeparableClosure K) := ι.toRingHom.toAlgebra
  have hc : algebraBaseMap E (SeparableClosure K) ≫ algebraBaseMap K E =
      algebraBaseMap K (SeparableClosure K) := by
    simp only [algebraBaseMap, ← Spec.map_comp]
    congr 1
    ext x
    exact congrArg Subtype.val (ι.commutes x)
  obtain ⟨pd, e₁, -, -⟩ := StarActionFiniteStage.exists_lift d' hc
  obtain ⟨-, -, e₂, -, -, -, -⟩ :=
    StarActionIndependence.starActionIndependence K (SeparableClosure K) G d.pinning pd
  let P₀ := d.pinning.toSplitPinning.rootDatum
  have : P₀.IsReduced := d.pinning.isReduced
  let : Fintype d.pinning.toSplitPinning.rootIndex := Fintype.ofFinite _
  let : Fintype pd.toSplitPinning.rootIndex := Fintype.ofFinite _
  let : Fintype d'.toSplitPinning.rootIndex := Fintype.ofFinite _
  let s : Fin 8 → d.pinning.rootIndex := fun k => (e.symm k).val
  have hA : ∀ a b, P₀.pairing (s a) (s b) = CartanMatrix.E 8 a b := by
    intro a b
    have h := hcartan (e.symm a) (e.symm b)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h
  have hscE := isSimplyConnectedFieldExtension K (SeparableClosure K) G hsc
  have hspan : P₀.corootSpan ℤ = ⊤ :=
    splitSimplyConnectedCorootSpanIndependent (SeparableClosure K) _ hscE _
      d.pinning.isSplitTorus _ d.pinning.isMaximalTorus _ d.pinning.rootDatum
      d.pinning.isRootDatum d.pinning.isReduced
  have h₀ := E8Casimir.sum_toLinearMap_coroot_smul_root (P := P₀) (s := s)
    hA d.pinning.base (fun k => (e.symm k).2) (fun a ha => ⟨e ⟨a, ha⟩, by simp [s]⟩) hspan
  have h₁ := E7Casimir.sum_toLinearMap_coroot_smul_root_of_equiv e₂ 60 h₀
  have h₂ := E7Casimir.sum_toLinearMap_coroot_smul_root_of_equiv_symm e₁ 60 h₁
  obtain ⟨Q, f, g, hQ, hfg⟩ := exists_inducedTorus_comp_eq_zsmul d' 60 h₂
  have hτ : (τ.map (CommGroupScheme.groupHom f)).IsTrivial :=
    isTrivial_of_isInducedTorus K L Q hQ _
  have h60 : ((60 : ℕ) • 𝟙 T) = f ≫ g := by
    rw [hfg, ← natCast_zsmul]
    rfl
  rw [h60]
  exact isTrivial_map_comp hτ (CommGroupScheme.groupHom g)

/-- The order bound of Proposition 6.21 for type `E₈`, with exponents `2`, `1` and `1`. -/
theorem typeE8MaximalTorusCocycleOrder : TypeE8MaximalTorusCocycleOrderStatement.{u} := by
  intro K _ _ G _ _ d e hsc habs hcartan T i hi L _ _ _ _ τ
  exact ⟨2, 1, 1, typeE8MaximalTorusCocycleExponent K G d e hsc habs hcartan T i hi L τ⟩

end Langlands.GroupScheme
