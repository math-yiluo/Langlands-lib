import Langlands.Ngo.Counting.PerverseLisse
import Langlands.Geometry.Perverse.GenericRankProof
import Langlands.Geometry.Perverse.LisseBoundaryProof
import Langlands.Geometry.Perverse.OpenIntermediateProof
import WeilConjectures.SixFunctors.ProEtale.Adic.IrreducibleLisse
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyPullback

/-! # Irreducible lisse sheaves yield simple middle perverse sheaves -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ProEtale
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Counting
open Geometry.Perverse

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {X U : Scheme.{u}} {k : Type u} [Field k]

/-- In the lowest possible ordinary degree, monomorphisms in the middle heart
are monomorphisms of module objects. -/
theorem mono_ordinary [TopologicalSpace.NoetherianSpace X]
    (d : ℕ) (hd : topologicalKrullDim X ≤ (d : ℕ∞)) (h : HasMiddleCut ℓ X 0)
    {A K : Heart ℓ X} (f : A ⟶ K) [Mono f] :
    Mono ((ordinary ℓ X (-(d : ℤ))).map f.hom) := by
  let : Abelian (Heart ℓ X) := (middleTStructure ℓ X h).abelianHeartFullSubcategory
  let S := ShortComplex.mk _ _ (cokernel.condition f)
  have hs : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
  obtain ⟨δ, hδ⟩ := (heart_shortExact_iff ℓ h S).mp hs
  let I := (ProEtale.boundedConstructible (coeff ℓ X)).ι
  let T := I.mapTriangle.obj (Triangle.mk S.f.hom S.g.hom δ)
  have ht : T ∈ distTriang _ := I.map_distinguished _ hδ
  let H := DerivedCategory.homologyFunctor (Modules ℓ X) 0
  have ha := H.homologySequence_exact₁ T ht (-(d : ℤ) - 1) (-(d : ℤ)) (by omega)
  have hge := ordinary_of_ge ℓ S.X₃.obj 0 d hd S.X₃.property.2
  have hz := (DerivedCategory.isGE_iff _ _).mp hge (-(d : ℤ) - 1) (by omega)
  exact ha.mono_g (hz.eq_of_src _ _)

theorem ordinary_vanish_of_lisse [IrreducibleSpace X] (a : X ⟶ Spec (.of k))
    (d : ℕ) (hd : topologicalKrullDim X = (d : ℕ∞))
    (K : Heart ℓ X) (hl : LisseCohomology ℓ K.obj) (q : ℤ) (hq : q ≠ -(d : ℤ)) :
    IsZero ((ordinary ℓ X q).obj K.obj) := by
  rcases hq.lt_or_gt with h | h
  · exact (DerivedCategory.isGE_iff _ _).mp (ordinary_of_ge ℓ K.obj 0 d hd.le K.property.2)
      q (by omega)
  · have : IrreducibleSpace (Over.mk a).left := inferInstanceAs (IrreducibleSpace X)
    have hle := (lisseSupportBound k ℓ (Over.mk a) d hd K.obj hl 0).mp K.property.1
    exact (DerivedCategory.isLE_iff _ _).mp hle q (by omega)

/-- The adic sheaf in any fixed ordinary degree commutes with pullback. -/
def adicOrdinaryPullIso (j : U ⟶ X) (K : Db ℓ X) (q : ℤ) :
    (adicUpperStar ℓ j).obj ((adicSheafEquivCondensedMod ℓ X).inverse.obj
      ((ordinary ℓ X q).obj K)) ≅ (adicSheafEquivCondensedMod ℓ U).inverse.obj
        ((ordinary ℓ U q).obj ((pull ℓ j).obj K)) :=
  let E := adicSheafEquivCondensedMod ℓ X
  let F := adicSheafEquivCondensedMod ℓ U
  F.unitIso.app _ ≪≫ F.inverse.mapIso ((adicUpperStarCompCondensedModIso ℓ j).app _ ≪≫
    (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) j).mapIso (E.counitIso.app _) ≪≫
    pullOrdinaryIso ℓ j K q)

private theorem iso_or_zero_on_open [TopologicalSpace.NoetherianSpace U] [IrreducibleSpace U]
    (a : U ⟶ Spec (.of k)) (d : ℕ)
    (hd : topologicalKrullDim U = (d : ℕ∞)) (h : HasMiddleCut ℓ U 0)
    {A K : Heart ℓ U} (f : A ⟶ K) [Mono f] (hA : LisseCohomology ℓ A.obj)
    (hK : ∀ q : ℤ, q ≠ -(d : ℤ) → IsZero ((ordinary ℓ U q).obj K.obj))
    (hir : IsIrreducibleAdicLocalSystem ((adicSheafEquivCondensedMod ℓ U).inverse.obj
      ((ordinary ℓ U (-(d : ℤ))).obj K.obj))) : IsZero A ∨ IsIso f := by
  let E := adicSheafEquivCondensedMod ℓ U
  let g := (ordinary ℓ U (-(d : ℤ))).map f.hom
  have : Mono g := mono_ordinary d hd.le h f
  have ha := ordinary_vanish_of_lisse a d hd A hA
  rcases hir.2.2 _ (E.inverse.map g) inferInstance
    (isAdicLisseSheaf_inverse_obj_of_isLocallyFree (hA _)) with hz | hi
  · left
    have ho (q : ℤ) : IsZero ((ordinary ℓ U q).obj A.obj) := by
      by_cases hq : q = -(d : ℤ)
      · subst q
        exact (E.functor.map_isZero hz).of_iso (E.counitIso.app _).symm
      · exact ha q hq
    have h0 : IsZero A.obj.obj := isZero_of_forall_isZero_homology (Profinite.padicAlgClRingObj ℓ) ho
    rw [IsZero.iff_id_eq_zero]
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    exact h0.eq_of_src _ _
  · right
    apply (isIso_iff_of_reflects_iso f (heart ℓ U).ι).mp
    apply (isIso_iff_of_reflects_iso f.hom (ProEtale.boundedConstructible (coeff ℓ U)).ι).mp
    apply (DerivedCategory.isIso_iff _ _).mpr
    intro q
    by_cases hq : q = -(d : ℤ)
    · subst q
      exact isIso_of_reflects_iso g E.inverse
    · exact (ha q hq).isIso (hK q hq) _

/-- On a smooth irreducible affine scheme, irreducibility of the local system
in degree `-d` implies simplicity in the arithmetic perverse heart. -/
theorem simple_of_irreducible [Finite k] (hne : ringChar k ≠ ℓ)
    [IsAffine X] [IrreducibleSpace X] (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a]
    [QuasiCompact a] (d : ℕ) [SmoothOfRelativeDimension d a]
    (K : Heart ℓ X) (hl : LisseCohomology ℓ K.obj)
    (hir : IsIrreducibleAdicLocalSystem (lisseOfPerverse d K hl).obj) : Simple K := by
  have hk : IsFiniteOrGeometric k := .inl inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : IsNoetherian X := ⟨⟩
  have : Smooth a := SmoothOfRelativeDimension.smooth d a
  have : AlgebraicGeometry.IsReduced X := isReduced_of_smooth a
  have : IsRegular X := IsRegular.of_smooth a
  let := abelianMiddle k hk ℓ hne X a
  constructor
  intro A f hf
  constructor
  · intro hi hz
    apply hir.2.1
    have h0 : IsZero K := by
      rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id f, congrArg (fun g => inv f ≫ g) hz, comp_zero]
    exact (adicSheafEquivCondensedMod ℓ X).inverse.map_isZero
      ((ordinary ℓ X (-(d : ℤ))).map_isZero ((isZero_heart_iff ℓ _).mp h0))
  intro hn
  obtain ⟨U, _, _, _, _, hA⟩ := genericLissity k ℓ X a A.obj
  have : QuasiCompact U.ι := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  have : SmoothOfRelativeDimension d (U.ι ≫ a) := by
    simpa only [zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + d) (U.ι ≫ a))
  let := abelianMiddle k hk ℓ hne U.toScheme (U.ι ≫ a)
  obtain ⟨_, _, hj, L, R, l, r, _, _⟩ := openHeart k hk ℓ hne X U.toScheme a U.ι
  have := l.isRightAdjoint
  have := r.isLeftAdjoint
  let J := restrictHeart ℓ U.ι hj
  have hb := lisseBoundary k hk ℓ hne X a d K hl U.toScheme U.ι hj
  have hi := hir.adicUpperStar U.ι (U.ι.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _))
  have hir' := hi.of_iso (adicOrdinaryPullIso U.ι K.obj (-(d : ℤ)))
  have hv (q : ℤ) (hq : q ≠ -(d : ℤ)) : IsZero ((ordinary ℓ U.toScheme q).obj (J.obj K).obj) := by
    have hz := ordinary_vanish_of_lisse a d (topologicalKrullDim_eq_of_smoothOfRelativeDimension a d)
      K hl q hq
    exact ((CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) U.ι).map_isZero hz).of_iso
      (pullOrdinaryIso ℓ U.ι K.obj q).symm
  rcases iso_or_zero_on_open (U.ι ≫ a) d (topologicalKrullDim_eq_of_smoothOfRelativeDimension (U.ι ≫ a) d)
    (hasMiddleCut k hk ℓ hne U.toScheme (U.ι ≫ a) 0) (J.map f) hA hv hir' with hz | hi'
  · exact (hn ((hb A hz).1 f)).elim
  · have : Epi f := hb.epi_of_map f
    exact isIso_of_mono_of_epi f

end Langlands.Ngo.Counting
