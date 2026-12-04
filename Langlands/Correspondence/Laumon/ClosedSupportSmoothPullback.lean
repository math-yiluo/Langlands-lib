import Langlands.MathlibBase
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DualizingFieldChange.Closed
import WeilConjectures.SmoothPurity.UpperShriekSmoothBaseChange
import WeilConjectures.SmoothPurity.UpperShriekBaseChangeReduction
import WeilConjectures.TraceFormula.Specialization.SmoothBaseChangePadicAlgCl

/-!
# Exceptional inverse image with closed support under smooth pullback

Smooth base change for the ordinary pushforward of the open complement
identifies the third terms of the two localization triangles. Adjunction
then identifies the map on their closed terms with exceptional exchange.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {Z X Z' X' : Over (Spec (.of k))}
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Z'.hom] [QuasiCompact Z'.hom] [IsSeparated Z'.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  {i : Z ⟶ X} {i' : Z' ⟶ X'} [IsClosedImmersion i.left] [IsClosedImmersion i'.left]
  {g : X' ⟶ X} {g' : Z' ⟶ Z}

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D[" W "]" => Dᵇc(Over.left W)⟦Λ⟧
local notation "P[" W "]" => boundedConstructible (condensedRingObj Λ (Over.left W))
local notation "R[" h "]" => boundedConstructibleLowerShriek ℓ h
local notation "C[" W "]" =>
  DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology W) Ab) (condensedRingObj Λ W))
local notation "T[" W "]" => C[Over.left W]

set_option backward.isDefEq.respectTransparency false in
private def closedLowerShriekCompatibility (f : Z ⟶ X) [IsClosedImmersion f.left] :
    R[f] ⋙ P[X].ι ≅ P[Z].ι ⋙ R((f.left)_*⟦Λ⟧) :=
  Functor.isoWhiskerRight (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ f) _ ≪≫
    boundedConstructibleLowerStarCompatibility ℓ f

set_option backward.isDefEq.respectTransparency false in
private def closedLowerShriekFullyFaithful (f : Z ⟶ X) [IsClosedImmersion f.left] :
    (R[f] ⋙ P[X].ι).FullyFaithful :=
  (P[Z].fullyFaithfulι.comp
    (derivedUpperStarLowerStarAdjunction Λ f.left).fullyFaithfulROfIsIsoCounit).ofIso
      (closedLowerShriekCompatibility ℓ f).symm

omit [IsClosedImmersion i.left] [IsClosedImmersion i'.left] in
/-- Exceptional exchange is the mate of the inverse of compact-support base change. -/
theorem upperShriekBaseChangeNatTrans_eq_mateEquiv_inv_hom (sq : IsPullback g' i' i g) :
    upperShriekBaseChangeNatTrans ℓ sq =
      mateEquiv (boundedConstructibleUpperShriekAdjunction ℓ i)
        (boundedConstructibleUpperShriekAdjunction ℓ i')
          (inv (lowerShriekBaseChangeIso ℓ sq).hom) := by
  rw [upperShriekBaseChangeNatTrans_eq_mateEquiv, IsIso.Iso.inv_hom]

omit [IsClosedImmersion i.left] [IsClosedImmersion i'.left] in
/-- The triangle criterion for the mate of the inverse of compact-support base change. The
compatibility of the inclusions with pullback and the full faithfulness of the closed pushforwards
are hypotheses, so that the criterion is applied to them as given terms. -/
private theorem isIso_upperShriekBaseChange_of_triangle (sq : IsPullback g' i' i g) (M : D[X])
    (hL : (R[i] ⋙ P[X].ι).FullyFaithful) (hL' : (R[i'] ⋙ P[X'].ι).FullyFaithful)
    (κ : boundedConstructibleUpperStar Λ ℓ g ⋙ P[X'].ι ≅ P[X].ι ⋙ L((g.left)^*⟦Λ⟧))
    (Tr : Triangle T[X]) (hT : Tr ∈ distTriang T[X])
    (hT' : (L((g.left)^*⟦Λ⟧)).mapTriangle.obj Tr ∈ distTriang T[X'])
    {Q : D[Z]} (e₁ : P[X].ι.obj (R[i].obj Q) ≅ Tr.obj₁) (e₂ : P[X].ι.obj M ≅ Tr.obj₂)
    (h₀ : ∀ B : D[Z], Subsingleton (P[X].ι.obj (R[i].obj B) ⟶ Tr.obj₃))
    (h₁ : ∀ B : D[Z], Subsingleton (P[X].ι.obj (R[i].obj B) ⟶ Tr.obj₃⟦(-1 : ℤ)⟧))
    (h₀' : ∀ B : D[Z'], Subsingleton (P[X'].ι.obj (R[i'].obj B) ⟶
      ((L((g.left)^*⟦Λ⟧)).mapTriangle.obj Tr).obj₃))
    (h₁' : ∀ B : D[Z'], Subsingleton (P[X'].ι.obj (R[i'].obj B) ⟶
      ((L((g.left)^*⟦Λ⟧)).mapTriangle.obj Tr).obj₃⟦(-1 : ℤ)⟧)) :
    IsIso (upperShriekBaseChange ℓ sq M) := by
  have h : IsIso ((mateEquiv (boundedConstructibleUpperShriekAdjunction ℓ i)
      (boundedConstructibleUpperShriekAdjunction ℓ i')
        (inv (lowerShriekBaseChangeIso ℓ sq).hom)).app M) :=
    isIso_mateEquiv_inv_app_of_triangle (boundedConstructibleUpperShriekAdjunction ℓ i)
    (boundedConstructibleUpperShriekAdjunction ℓ i') (lowerShriekBaseChangeIso ℓ sq).hom
      P[X].fullyFaithfulι P[X'].fullyFaithfulι hL hL' (L((g.left)^*⟦Λ⟧)) κ Tr hT hT' e₁ e₂
      h₀ h₁ h₀' h₁'
  rwa [upperShriekBaseChange_eq_upperShriekBaseChangeNatTrans_app,
    upperShriekBaseChangeNatTrans_eq_mateEquiv_inv_hom]

private theorem subsingleton_hom_closed_to_open {U : Scheme.{u}}
    (j : U ⟶ X.left) [IsOpenImmersion j]
    (hji : Disjoint (Set.range j.base) (Set.range i.left.base))
    (B : D[Z]) (N : C[U]) {W : T[X]} (e : W ≅ (R((j)_*⟦Λ⟧)).obj N) :
    Subsingleton (P[X].ι.obj (R[i].obj B) ⟶ W) :=
  @Equiv.subsingleton _ _ (Iso.homCongr ((closedLowerShriekCompatibility ℓ i).app B) e)
    ((derivedUpperStarLowerStarAdjunction Λ j).subsingleton_hom_of_isZero
      (isZero_leftDerivedUpperStar_obj_rightDerivedLowerStar_obj_of_disjoint
        Λ j i.left hji B.obj) N)

private theorem subsingleton_hom_closed_to_open_shift {U : Scheme.{u}}
    (j : U ⟶ X.left) [IsOpenImmersion j]
    (hji : Disjoint (Set.range j.base) (Set.range i.left.base))
    (B : D[Z]) (N : C[U]) {W : T[X]} (e : W ≅ (R((j)_*⟦Λ⟧)).obj N) (d : ℤ) :
    Subsingleton (P[X].ι.obj (R[i].obj B) ⟶ W⟦d⟧) :=
  @Equiv.subsingleton _ _
    (Iso.homCongr ((closedLowerShriekCompatibility ℓ i).app B) ((shiftFunctor _ d).mapIso e))
    (subsingleton_hom_rightDerivedLowerStar_shift_of_disjoint Λ j i.left hji B.obj N d)

private theorem exists_closedSupportTriangle (M : D[X]) (V : X.left.Opens)
    (hcompl : IsCompl (Set.range i.left.base) (Set.range V.ι.base)) :
    ∃ (Tr : Triangle T[X]) (Q : D[Z]), Tr ∈ distTriang T[X] ∧
      Nonempty (P[X].ι.obj (R[i].obj Q) ≅ Tr.obj₁) ∧
      Nonempty (P[X].ι.obj M ≅ Tr.obj₂) ∧
      Nonempty (Tr.obj₃ ≅ (R((V.ι)_*⟦Λ⟧)).obj ((L((V.ι)^*⟦Λ⟧)).obj M.obj)) := by
  have : IsNoetherian X.left := ⟨⟩
  have : IsNoetherian V.toScheme := ⟨⟩
  let adjV := derivedUpperStarLowerStarAdjunction Λ V.ι
  obtain ⟨K, f, δ, hK⟩ := distinguished_cocone_triangle₁ (adjV.unit.app M.obj)
  have hjK := isZero_map_obj_of_distinguished_unit_triangle adjV f δ hK
  have hiK : IsIso ((derivedUpperStarLowerStarAdjunction Λ i.left).unit.app K) :=
    isIso_derivedUpperStarLowerStarAdjunction_unit_app_of_isZero _ V.ι i.left hcompl hjK
  let v : Over (Spec (.of k)) := Over.mk (V.ι ≫ X.hom)
  let j : v ⟶ X := Over.homMk V.ι
  have : LocallyOfFiniteType v.hom := inferInstanceAs (LocallyOfFiniteType (V.ι ≫ X.hom))
  have : QuasiCompact v.hom := inferInstanceAs (QuasiCompact (V.ι ≫ X.hom))
  have : IsSeparated v.hom := inferInstanceAs (IsSeparated (V.ι ≫ X.hom))
  have hjM := boundedConstructible_leftDerivedUpperStar_obj_of_scheme Λ V.ι M.obj M.property
  have hRj := boundedConstructible_rightDerivedLowerStar_obj ℓ j ⟨_, hjM⟩
  have hKc : boundedConstructible _ K :=
    (boundedConstructible _).ext_of_isTriangulatedClosed₁ _ hK M.property hRj
  let Q : D[Z] :=
    ⟨(L((i.left)^*⟦Λ⟧)).obj K,
      boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ i.left K hKc⟩
  let e₁ : P[X].ι.obj (R[i].obj Q) ≅ K :=
    (closedLowerShriekCompatibility ℓ i).app Q ≪≫
      (asIso ((derivedUpperStarLowerStarAdjunction Λ i.left).unit.app K)).symm
  let Tr := Triangle.mk f (adjV.unit.app M.obj) δ
  exact ⟨Tr, Q, hK, ⟨e₁⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩

private theorem isIso_upperShriekBaseChange_of_open_complement
    (sq : IsPullback g' i' i g) (M : D[X])
    {U U' : Scheme.{u}} (j : U ⟶ X.left) (j' : U' ⟶ X'.left)
    [IsOpenImmersion j] [IsOpenImmersion j']
    (hji : Disjoint (Set.range j.base) (Set.range i.left.base))
    (hji' : Disjoint (Set.range j'.base) (Set.range i'.left.base))
    (Tr : Triangle T[X]) (hTr : Tr ∈ distTriang T[X])
    {Q : D[Z]} (e₁ : P[X].ι.obj (R[i].obj Q) ≅ Tr.obj₁) (e₂ : P[X].ι.obj M ≅ Tr.obj₂)
    (N : C[U]) (N' : C[U'])
    (e₃ : Tr.obj₃ ≅ (R((j)_*⟦Λ⟧)).obj N)
    (e₃' : (L((g.left)^*⟦Λ⟧)).obj Tr.obj₃ ≅ (R((j')_*⟦Λ⟧)).obj N') :
    IsIso (upperShriekBaseChange ℓ sq M) := by
  let F := L((g.left)^*⟦Λ⟧)
  have hTr' : F.mapTriangle.obj Tr ∈ distTriang _ := F.map_distinguished _ hTr
  have h₀ : ∀ B : D[Z], Subsingleton (P[X].ι.obj (R[i].obj B) ⟶ Tr.obj₃) := fun B ↦
    subsingleton_hom_closed_to_open ℓ j hji B N e₃
  have h₁ : ∀ B : D[Z], Subsingleton (P[X].ι.obj (R[i].obj B) ⟶ Tr.obj₃⟦(-1 : ℤ)⟧) := fun B ↦
    subsingleton_hom_closed_to_open_shift ℓ j hji B N e₃ (-1)
  have h₀' : ∀ B : D[Z'], Subsingleton (P[X'].ι.obj (R[i'].obj B) ⟶
      (F.mapTriangle.obj Tr).obj₃) := fun B ↦
    subsingleton_hom_closed_to_open ℓ j' hji' B N' e₃'
  have h₁' : ∀ B : D[Z'], Subsingleton (P[X'].ι.obj (R[i'].obj B) ⟶
      (F.mapTriangle.obj Tr).obj₃⟦(-1 : ℤ)⟧) := fun B ↦
    subsingleton_hom_closed_to_open_shift ℓ j' hji' B N' e₃' (-1)
  exact isIso_upperShriekBaseChange_of_triangle ℓ sq M
    (closedLowerShriekFullyFaithful ℓ i) (closedLowerShriekFullyFaithful ℓ i')
    (boundedConstructibleUpperStarCompatibility Λ ℓ g) Tr hTr hTr' e₁ e₂ h₀ h₁ h₀' h₁'

set_option maxHeartbeats 240000 in
omit [IsSeparated X.hom] [IsSeparated X'.hom] in
private theorem exists_smoothOpenBaseChangeIso (g : X' ⟶ X) [Smooth g.left]
    (V : X.left.Opens) (M : D[X]) :
    Nonempty ((L((g.left)^*⟦Λ⟧)).obj ((R((V.ι)_*⟦Λ⟧)).obj ((L((V.ι)^*⟦Λ⟧)).obj M.obj)) ≅
      (R((((g.left ⁻¹ᵁ V).ι))_*⟦Λ⟧)).obj
        ((L(((g.left ∣_ V))^*⟦Λ⟧)).obj ((L((V.ι)^*⟦Λ⟧)).obj M.obj))) := by
  have : IsNoetherian X.left := ⟨⟩
  have : IsNoetherian X'.left := ⟨⟩
  have : IsNoetherian V.toScheme := ⟨⟩
  have : IsNoetherian (g.left ⁻¹ᵁ V).toScheme := ⟨⟩
  have sqV : IsPullback (g.left ∣_ V) (g.left ⁻¹ᵁ V).ι V.ι g.left :=
    isPullback_morphismRestrict g.left V
  have hℓ : IsUnit (ℓ : Γ(X.left, ⊤)) := by
    simpa only [map_natCast] using (isUnit_natCast_spec ℓ k).map X.hom.appTop.hom
  have hβ := isIso_baseChangeMap_app_leftDerivedUpperStar_padicAlgCl_of_smooth ℓ
    g.left sqV hℓ V.ι M.property
  exact ⟨@asIso _ _ _ _ _ hβ⟩

set_option maxHeartbeats 240000 in
private theorem isIso_upperShriekBaseChange_of_open_complement_exchange
    (sq : IsPullback g' i' i g) (M : D[X])
    (V : X.left.Opens) (V' : X'.left.Opens)
    (hcompl : IsCompl (Set.range i.left.base) (Set.range V.ι.base))
    (hd : Disjoint (Set.range V'.ι.base) (Set.range i'.left.base))
    (N' : C[V'.toScheme])
    (e : (L((g.left)^*⟦Λ⟧)).obj
      ((R((V.ι)_*⟦Λ⟧)).obj ((L((V.ι)^*⟦Λ⟧)).obj M.obj)) ≅ (R((V'.ι)_*⟦Λ⟧)).obj N') :
    IsIso (upperShriekBaseChange ℓ sq M) := by
  obtain ⟨Tr, Q, hK, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_closedSupportTriangle ℓ M V hcompl
  exact isIso_upperShriekBaseChange_of_open_complement ℓ sq M V.ι V'.ι hcompl.symm.disjoint hd
    Tr hK e₁ e₂ _ N' e₃ (((L((g.left)^*⟦Λ⟧)).mapIso e₃) ≪≫ e)

set_option maxHeartbeats 180000 in
/-- The exceptional inverse image along a closed immersion commutes with smooth base change. -/
theorem isIso_upperShriekBaseChange_of_closed_of_smooth (sq : IsPullback g' i' i g) [Smooth g.left]
    (M : D[X]) : IsIso (upperShriekBaseChange ℓ sq M) := by
  let V : X.left.Opens := i.left.openComplement
  let V' : X'.left.Opens := g.left ⁻¹ᵁ V
  have hcompl : IsCompl (Set.range i.left.base) (Set.range V.ι.base) := by
    rw [Scheme.Opens.range_ι V]
    exact isCompl_compl
  have hV' : Disjoint (Set.range V'.ι.base) (Set.range i'.left.base) := by
    rw [Scheme.Opens.range_ι, Set.disjoint_left]
    rintro _ hx ⟨z, rfl⟩
    have hx' : g.left (i'.left z) ∉ Set.range i.left.base := hx
    refine hx' ⟨g'.left z, ?_⟩
    exact congrArg (fun h : Z'.left ⟶ X.left ↦ h z) sq.overLeft.w
  obtain ⟨e⟩ := exists_smoothOpenBaseChangeIso ℓ g V M
  exact isIso_upperShriekBaseChange_of_open_complement_exchange ℓ sq M V V' hcompl hV' _ e

end AlgebraicGeometry.ProEtale.CondensedRing

#print axioms AlgebraicGeometry.ProEtale.CondensedRing.isIso_upperShriekBaseChange_of_closed_of_smooth
