import Langlands.Geometry.Perverse.SmoothReduction
import Langlands.Geometry.Perverse.GenericCutProof
import Langlands.Geometry.Perverse.GenericLissityProof
import Langlands.Geometry.Perverse.OrdinaryBoundsProof

/-! # Middle truncation from a single sheaf test -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj ZeroObject
open DerivedCategory.TStructure AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}

private theorem homZeroByDegrees (A : DerivedCategory (Modules ℓ X)) (m : ℤ)
    (P : ObjectProperty (Modules ℓ X)) [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
    (h : ∀ q : ℤ, m ≤ q → ∀ M : Modules ℓ X, P M →
      ∀ f : A ⟶ (DerivedCategory.singleFunctor _ q).obj M, f = 0)
    (r : ℕ) (B : DerivedCategory (Modules ℓ X)) [B.IsGE m] [B.IsLE (m + r - 1)]
    (hB : DerivedCategory.homologyProperty P B) : ∀ f : A ⟶ B, f = 0 := by
  induction r generalizing B with
  | zero =>
    have hz : 𝟙 B = 0 := t.zero_of_isLE_of_isGE _ (m + (0 : ℕ) - 1) m (by omega)
      (inferInstanceAs (B.IsLE (m + (0 : ℕ) - 1))) (inferInstanceAs (B.IsGE m))
    intro f
    exact (Category.comp_id f).symm.trans (by rw [hz, comp_zero])
  | succ r ih =>
    let b : ℤ := m + r
    let T := (t.triangleLEGE (b - 1) b (by omega)).obj B
    have ht : T ∈ distTriang _ := t.triangleLEGE_distinguished _ _ _ B
    have : t.IsLE B b := t.isLE_of_le B (m + (r + 1 : ℕ) - 1) b (by omega)
    have : T.obj₃.IsLE b := inferInstanceAs (t.IsLE ((t.truncGE b).obj B) b)
    have : T.obj₃.IsGE b := inferInstanceAs (t.IsGE ((t.truncGE b).obj B) b)
    have : T.obj₁.IsLE (m + r - 1) := inferInstanceAs (t.IsLE ((t.truncLE (b - 1)).obj B) (b - 1))
    have : T.obj₁.IsGE m := inferInstanceAs (t.IsGE ((t.truncLE (b - 1)).obj B) m)
    obtain ⟨M, ⟨e⟩⟩ := T.obj₃.exists_iso_singleFunctor_obj_of_isGE_of_isLE b
    have hM := P.prop_of_iso ((DerivedCategory.homologyFunctor _ b).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ b).app M)
      (DerivedCategory.homologyProperty_truncGE hB b b)
    intro f
    have hf : f ≫ T.mor₂ = 0 := by
      rw [← cancel_mono e.hom, zero_comp]
      exact h b (by omega) M hM _
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T ht f hf
    rw [hg, ih T.obj₁ (DerivedCategory.homologyProperty_truncLE hB (b - 1)) g, zero_comp]
    rfl

private theorem shiftTest [TopologicalSpace.NoetherianSpace X] (d : ℕ)
    (h : ∀ M : Modules ℓ X, ProEtale.IsLocallyFree (coeff ℓ X) M →
      ∀ A : Db ℓ X, le ℓ X ((d : ℤ) - 1) A →
        ∀ f : A.obj ⟶ (DerivedCategory.singleFunctor _ 0).obj M, f = 0)
    (m : ℤ) (A : Db ℓ X) (hA : le ℓ X (m + d - 1) A) (q : ℤ) (hq : m ≤ q)
    (M : Modules ℓ X) (hM : ProEtale.IsLocallyFree (coeff ℓ X) M)
    (f : A.obj ⟶ (DerivedCategory.singleFunctor _ q).obj M) : f = 0 := by
  have ha := le_shift ℓ X _ q ((d : ℤ) - 1) rfl A
    (le_mono ℓ X (by omega : m + d - 1 ≤ q + ((d : ℤ) - 1)) A hA)
  let e := ((ProEtale.boundedConstructible (coeff ℓ X)).ι.commShiftIso q).app A
  let e' := ((DerivedCategory.singleFunctors (Modules ℓ X)).shiftIso q 0 q (by omega)).app M
  apply (shiftFunctor _ q).map_eq_zero_iff.mp
  rw [← cancel_epi e.hom, comp_zero, ← cancel_mono e'.hom, zero_comp]
  exact h M hM _ ha _

private theorem lisseCut [TopologicalSpace.NoetherianSpace X] (d : ℕ)
    (hd : topologicalKrullDim X ≤ (d : ℕ∞))
    (h : ∀ M : Modules ℓ X, ProEtale.IsLocallyFree (coeff ℓ X) M →
      ∀ A : Db ℓ X, le ℓ X ((d : ℤ) - 1) A →
        ∀ f : A.obj ⟶ (DerivedCategory.singleFunctor _ 0).obj M, f = 0)
    (K : Db ℓ X) (hl : LisseCohomology ℓ K) (n : ℤ) : HasMiddleCutFor ℓ K n := by
  let m : ℤ := n - d + 1
  let A : Db ℓ X := ⟨_, (ordinary_truncations ℓ K (n - d)).1⟩
  let B : Db ℓ X := ⟨_, (ordinary_truncations ℓ K m).2⟩
  refine ⟨A, B, le_of_ordinary ℓ A n d hd ?_, ?_, (t.truncLEι (n - d)).app K.obj,
    (t.truncGEπ m).app K.obj, (t.truncGEδLE (n - d) m rfl).app K.obj,
    t.triangleLEGE_distinguished (n - d) m rfl K.obj⟩
  · exact inferInstanceAs (t.IsLE ((t.truncLE (n - d)).obj K.obj) (n - d))
  intro L hL f
  apply ObjectProperty.hom_ext
  let P : ObjectProperty (Modules ℓ X) := ProEtale.IsLocallyFree (coeff ℓ X)
  have : P.IsClosedUnderIsomorphisms := ⟨fun e hM ↦ hM.of_iso e⟩
  have : P.ContainsZero := ⟨0, isZero_zero _,
    isLocallyFree_of_isLocallyFinitelyPresented_of_noetherianSpace ℓ X
      (ProEtale.isLocallyFinitelyPresented_of_isZero _ (isZero_zero _))⟩
  have hK : DerivedCategory.homologyProperty P K.obj := hl
  obtain ⟨b, hb⟩ := B.property.1.2
  have : B.obj.IsGE m := inferInstanceAs (t.IsGE ((t.truncGE m).obj K.obj) m)
  have : B.obj.IsLE (m + (b + 1 - m).toNat - 1) := t.isLE_of_le _ b _ (by omega)
  have hL' : le ℓ X (m + d - 1) L := by rwa [show m + d - 1 = n + 1 - 1 by omega]
  exact homZeroByDegrees ℓ L.obj m P (shiftTest ℓ d h m L hL') (b + 1 - m).toNat B.obj
    (DerivedCategory.homologyProperty_truncGE hK m) f.hom

/-- Truncate the ordinary complex at the cut shifted by the relative dimension. -/
theorem genericCut_of_smoothOrthogonality (h : SmoothOrthogonalityStatement.{u}) :
    GenericCutStatement.{u} := by
  intro F _ hF ℓ _ hne X _ _ a _ _ K n
  have : PerfectField F := by
    rcases hF with hf | ⟨k, hk, hfin, ha, halg⟩
    · infer_instance
    · have : IsAlgClosed F := halg.1
      infer_instance
  obtain ⟨U, d, ha, hi, hd, hl⟩ := genericLissity F ℓ X a K
  have : IsAffine U.toScheme := ha
  have : IrreducibleSpace U.toScheme := hi
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact U.ι := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  exact ⟨U, (isIrreducible_iff_irreducibleSpace.mpr hi).nonempty,
    lisseCut ℓ d (topologicalKrullDim_le_of_smoothOfRelativeDimension (U.ι ≫ a) d)
      (h F hF ℓ hne U.toScheme (U.ι ≫ a) d) _ hl n⟩

theorem smoothReduction : SmoothReductionStatement.{u} :=
  fun h ↦ genericReduction (genericCut_of_smoothOrthogonality h)

end Langlands.Geometry.Perverse
