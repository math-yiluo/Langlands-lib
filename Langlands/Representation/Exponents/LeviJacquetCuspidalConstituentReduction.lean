import Langlands.Representation.Geometric.FullIntersectionIrreducible
import Langlands.Representation.Exponents.IsoParabolicInduction
import Langlands.Representation.Exponents.LeviInductionNoSupercuspidalSubquotientStatement
import Langlands.Representation.Filtration.ActualGradedExtraction
import Langlands.Representation.Filtration.SingleSurvivingGrade

/-! # Supercuspidal constituents of geometric Jacquet pieces -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

private theorem iso_of_irreducible_subquotient
    {H : Type u} [Group H] [TopologicalSpace H]
    {D A : SmoothRep.{0, u, max u v} ℂ H}
    (hD : D.IsIrreducible) (hA : A.IsIrreducible)
    (hDA : SmoothRep.IsSubquotient D A) : Nonempty (D ≅ A) := by
  let := hD
  let := hA
  let : Nontrivial D :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) D.representation.asModule
  obtain ⟨C, i, q, hi, hq⟩ := SmoothRep.isSubquotient_iff_exists.mp hDA
  have hi0 : SmoothRep.hom i ≠ 0 := by
    intro hz
    obtain ⟨d, hd⟩ := exists_ne (0 : D)
    obtain ⟨c, rfl⟩ := hq d
    have hc : c = 0 := hi (by rw [hz]; rfl)
    exact hd (by rw [hc]; exact (SmoothRep.hom q).toLinearMap.map_zero)
  have his : Function.Surjective (SmoothRep.hom i) :=
    (Representation.IsIrreducible.surjective_or_eq_zero
      (SmoothRep.hom i)).resolve_right hi0
  let e : C ≅ A := SmoothRep.mkIso ((SmoothRep.hom i).ofBijective ⟨hi, his⟩)
  let f : A ⟶ D := e.inv ≫ q
  have hfs : Function.Surjective (SmoothRep.hom f) :=
    hq.comp (SmoothRep.hom_hom_surjective e.symm)
  have hf0 : SmoothRep.hom f ≠ 0 := by
    intro hz
    obtain ⟨d, hd⟩ := exists_ne (0 : D)
    obtain ⟨a, rfl⟩ := hfs d
    exact hd (by rw [hz]; rfl)
  exact ⟨(SmoothRep.mkIso ((SmoothRep.hom f).ofBijective
    ((Representation.IsIrreducible.bijective_or_eq_zero
      (SmoothRep.hom f)).resolve_right hf0))).symm⟩

variable {k : Type u} [Field k] [TopologicalSpace k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance constituentAmbientPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  {P M N Q L U : GroupScheme (Spec (CommRingCat.of k))}

namespace GeometricLemmaIntersectionDatum

variable {p : P ⟶ G} {l : M ⟶ P} {r : N ⟶ P} {hp : IsParabolicSubgroup p}
  {hr : LeviSubgroup.IsGeometricUnipotentRadical r} {hl : IsRationalLeviSubgroup l}
  {hmul : IsIso (subgroupMultiplication l r)}
  {q : Q ⟶ G} {lQ : L ⟶ Q} {rQ : U ⟶ Q} {hq : IsParabolicSubgroup q}
  {hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ} {hlQ : IsRationalLeviSubgroup lQ}
  {hmulQ : IsIso (subgroupMultiplication lQ rQ)} {z : rationalPoints G}
  (D : GeometricLemmaIntersectionDatum p l r hp hr hl hmul q lQ rQ hq hrQ hlQ hmulQ z)

/-- When both intersection parabolics are full, their conjugation extends to
the original outer Levis. Its direction is from the target Levi to the source. -/
def fullIntersectionConjugation [IsIso D.p'] [IsIso D.q'] : L ≅ M :=
  haveI := D.hl'.isIso_of_isIso_parabolic (p := D.p') hl.isConnectedReductive
  haveI := D.hlQ'.isIso_of_isIso_parabolic (p := D.q') hlQ.isConnectedReductive
  (asIso (D.lQ' ≫ D.q')).symm ≪≫ D.φ ≪≫ asIso (D.l' ≫ D.p')

omit [T2Space k] [IsAffineHom G.X.hom] [LocallyCompactSpace (rationalPoints G)]
  [NonarchimedeanGroup (rationalPoints G)] in
/-- The extended conjugation has the original ambient conjugacy equation. -/
theorem fullIntersectionConjugation_comp [IsIso D.p'] [IsIso D.q'] :
    D.fullIntersectionConjugation.hom ≫ l ≫ p =
      lQ ≫ q ≫ (G.innerIso z).hom := by
  have := D.hl'.isIso_of_isIso_parabolic (p := D.p') hl.isConnectedReductive
  have := D.hlQ'.isIso_of_isIso_parabolic (p := D.q') hlQ.isConnectedReductive
  simp only [fullIntersectionConjugation, Iso.trans_hom, Iso.symm_hom,
    asIso_inv, asIso_hom, Category.assoc]
  rw [D.φ_comp, ← Category.assoc D.lQ' D.q', IsIso.inv_hom_id_assoc]

omit [T2Space k] [IsAffineHom G.X.hom] [LocallyCompactSpace (rationalPoints G)]
  [NonarchimedeanGroup (rationalPoints G)] in
/-- The inverse conjugation has the reverse ambient equation. -/
theorem fullIntersectionConjugation_inv_comp [IsIso D.p'] [IsIso D.q'] :
    D.fullIntersectionConjugation.inv ≫ lQ ≫ q =
      l ≫ p ≫ (G.innerIso z).inv := by
  have h := congrArg
    (fun f : L ⟶ G => D.fullIntersectionConjugation.inv ≫ f ≫ (G.innerIso z).inv)
    D.fullIntersectionConjugation_comp
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using h.symm

omit [T2Space k] [IsAffineHom G.X.hom] [LocallyCompactSpace (rationalPoints G)]
  [NonarchimedeanGroup (rationalPoints G)] in
/-- On rational points the extended conjugation is the original intersection
conjugation between the two full Levi inclusions. -/
theorem fullIntersectionConjugation_map_rationalPoints
    [IsIso D.p'] [IsIso D.q'] (a : rationalPoints D.L') :
    rationalPoints.map D.fullIntersectionConjugation.hom
        (rationalPoints.map (D.lQ' ≫ D.q') a) =
      rationalPoints.map (D.l' ≫ D.p') (rationalPoints.map D.φ.hom a) := by
  have := D.hl'.isIso_of_isIso_parabolic (p := D.p') hl.isConnectedReductive
  have := D.hlQ'.isIso_of_isIso_parabolic (p := D.q') hlQ.isConnectedReductive
  have h : (D.lQ' ≫ D.q') ≫ D.fullIntersectionConjugation.hom =
      D.φ.hom ≫ D.l' ≫ D.p' := by
    simp only [fullIntersectionConjugation, Iso.trans_hom, Iso.symm_hom,
      asIso_inv, asIso_hom, IsIso.hom_inv_id_assoc]
  rw [← pointMap_comp_apply, h, pointMap_comp_apply]

/-- A full/full geometric piece has the original inducing carrier. -/
def fullPieceCarrierEquiv [IsIso D.p'] [IsIso D.q']
    (ρ : letI := leviPointTopology l hl; SmoothRep.{0, u, v} ℂ (rationalPoints M)) :
    D.pieceFunctor.obj ρ ≃ₗ[ℂ] ρ :=
  haveI := hl.isConnectedReductive.isAffineHom
  letI := leviPointTopology l hl
  haveI := leviPoints_locallyCompactSpace p l hp hl
  haveI := leviPoints_nonarchimedeanGroup p l hp hl
  haveI := hlQ.isConnectedReductive.isAffineHom
  letI := leviPointTopology lQ hlQ
  haveI := leviPoints_locallyCompactSpace q lQ hq hlQ
  haveI := leviPoints_nonarchimedeanGroup q lQ hq hlQ
  letI := leviPointTopology D.l' D.hl'
  letI := leviPointTopology D.lQ' D.hlQ'
  haveI := D.hl'.isIso_of_isIso_parabolic (p := D.p') hl.isConnectedReductive
  haveI := D.hlQ'.isIso_of_isIso_parabolic (p := D.q') hlQ.isConnectedReductive
  (isoParabolicInductionEquiv D.q' D.lQ' D.rQ' D.hq' D.hrQ' D.hlQ' D.hmulQ'
      ((SmoothRep.pullbackFunctor D.e).obj
        ((leviJacquetFunctor D.p' D.l' D.r' D.hp' D.hr' D.hl' D.hmul').obj ρ))).trans
    (fullLeviJacquetEquiv D.p' D.l' D.r' D.hp' D.hr' D.hl' D.hmul' ρ)

/-- The full-piece carrier equivalence intertwines by the actual extended
conjugation of the two outer Levis. -/
theorem fullPieceCarrierEquiv_representation [IsIso D.p'] [IsIso D.q']
    (ρ : letI := leviPointTopology l hl; SmoothRep.{0, u, v} ℂ (rationalPoints M))
    (m : rationalPoints L) (x : D.pieceFunctor.obj ρ) :
    letI := leviPointTopology l hl
    D.fullPieceCarrierEquiv ρ ((D.pieceFunctor.obj ρ).ρ m x) =
      ρ.representation (rationalPoints.map D.fullIntersectionConjugation.hom m)
        (D.fullPieceCarrierEquiv ρ x) := by
  have := hl.isConnectedReductive.isAffineHom
  let := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  have := hlQ.isConnectedReductive.isAffineHom
  let := leviPointTopology lQ hlQ
  have := leviPoints_locallyCompactSpace q lQ hq hlQ
  have := leviPoints_nonarchimedeanGroup q lQ hq hlQ
  let := leviPointTopology D.l' D.hl'
  let := leviPointTopology D.lQ' D.hlQ'
  have := D.hl'.isIso_of_isIso_parabolic (p := D.p') hl.isConnectedReductive
  have := D.hlQ'.isIso_of_isIso_parabolic (p := D.q') hlQ.isConnectedReductive
  obtain ⟨a, rfl⟩ : ∃ a, rationalPoints.map (D.lQ' ≫ D.q') a = m :=
    ⟨rationalPoints.map (inv (D.lQ' ≫ D.q')) m, by
      rw [← pointMap_comp_apply, IsIso.inv_hom_id]
      simp [rationalPoints.map_apply]⟩
  rw [D.fullIntersectionConjugation_map_rationalPoints, ← D.e_apply]
  exact (congrArg (fullLeviJacquetEquiv D.p' D.l' D.r' D.hp' D.hr' D.hl' D.hmul' ρ)
    (isoParabolicInductionEquiv_map D.q' D.lQ' D.rQ' D.hq' D.hrQ' D.hlQ' D.hmulQ' _ a x)).trans
      (fullLeviJacquetEquiv_representation D.p' D.l' D.r' D.hp' D.hr' D.hl' D.hmul' ρ (D.e a) _)

end GeometricLemmaIntersectionDatum

end Langlands.Aubert.General.RepresentedParabolic

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- The pointwise inducing-data conclusion used in VI.5.4: an irreducible
supercuspidal constituent of a Jacquet module of supercuspidal induction
recovers the original inducing datum by actual ambient conjugation. -/
def LeviJacquetCuspidalConstituentAssociationStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [T2Space k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G),
    haveI := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
    ∀ [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
      (P M N Q L U : GroupScheme (Spec (CommRingCat.of k)))
      (p : P ⟶ G) (l : M ⟶ P) (r : N ⟶ P)
      (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
      (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
      (hmul : IsIso (subgroupMultiplication l r))
      (q : Q ⟶ G) (lQ : L ⟶ Q) (rQ : U ⟶ Q)
      (hq : IsParabolicSubgroup q) (hlQ : IsRationalLeviSubgroup lQ)
      (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
      (hmulQ : IsIso (subgroupMultiplication lQ rQ)),
      haveI := hl.isConnectedReductive.isAffineHom
      letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
      haveI := leviPoints_locallyCompactSpace p l hp hl
      haveI := leviPoints_nonarchimedeanGroup p l hp hl
      haveI := hlQ.isConnectedReductive.isAffineHom
      letI : TopologicalSpace (rationalPoints L) := leviPointTopology lQ hlQ
      haveI := leviPoints_locallyCompactSpace q lQ hq hlQ
      haveI := leviPoints_nonarchimedeanGroup q lQ hq hlQ
      ∀ (ρ : SmoothRep.{0, u, v} ℂ (rationalPoints M))
        (σ : SmoothRep.{0, u, max u v} ℂ (rationalPoints L)),
        ρ.IsIrreducible →
        (∀ (P₁ M₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
          (p₁ : P₁ ⟶ M) (l₁ : M₁ ⟶ P₁) (r₁ : U₁ ⟶ P₁)
          (hp₁ : IsParabolicSubgroup p₁) (hl₁ : IsRationalLeviSubgroup l₁)
          (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
          (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)),
          ¬ IsIso p₁ → Subsingleton ((jacquetFunctor p₁ l₁ r₁ hp₁ hr₁ hl₁ hmul₁).obj ρ)) →
        σ.IsIrreducible →
        (∀ (P₁ M₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
          (p₁ : P₁ ⟶ L) (l₁ : M₁ ⟶ P₁) (r₁ : U₁ ⟶ P₁)
          (hp₁ : IsParabolicSubgroup p₁) (hl₁ : IsRationalLeviSubgroup l₁)
          (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
          (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)),
          ¬ IsIso p₁ → Subsingleton ((jacquetFunctor p₁ l₁ r₁ hp₁ hr₁ hl₁ hmul₁).obj σ)) →
        SmoothRep.IsSubquotient σ
          ((leviJacquetFunctor q lQ rQ hq hrQ hlQ hmulQ).obj
            ((leviInductionFunctor p l r hp hr hl hmul).obj ρ)) →
        ∃ (g : rationalPoints G) (φ : M ≅ L),
          φ.hom ≫ lQ ≫ q = l ≫ p ≫ (G.innerIso g).hom ∧
          ∃ T : ρ ≃ₗ[ℂ] σ, ∀ (m : rationalPoints M) (x : ρ),
            T (ρ.representation m x) =
              σ.representation (rationalPoints.map φ.hom m) (T x)

/-- Conditional geometric extraction from the represented geometric lemma and VI.5.2. -/
theorem leviJacquetCuspidalConstituentAssociation_of_geometricLemma
    (hgeom : RepresentedGeometricLemmaStatement.{u, v})
    (hind : LeviInductionNoSupercuspidalSubquotientStatement.{u, v}) :
    LeviJacquetCuspidalConstituentAssociationStatement.{u, v} := by
  intro k _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P M N Q L U p l r hp hl hr hmul q lQ rQ hq hlQ hrQ hmulQ
  have := hl.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  have := hlQ.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints L) := leviPointTopology lQ hlQ
  have := leviPoints_locallyCompactSpace q lQ hq hlQ
  have := leviPoints_nonarchimedeanGroup q lQ hq hlQ
  intro ρ σ hρ hρsc hσ hσsc hsub
  obtain ⟨m, c, z, hz, D, e, s, hs⟩ :=
    hgeom k G hG P M N Q L U p l r hp hl hr hmul q lQ rQ hq hlQ hrQ hmulQ
  obtain ⟨j, hj⟩ := (s.atObject ρ).exists_smoothGradedObject_subquotient hσ hsub
  let d := D (e j)
  have := d.hl'.isConnectedReductive.isAffineHom
  have := d.hlQ'.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints d.M') := leviPointTopology d.l' d.hl'
  let : TopologicalSpace (rationalPoints d.L') := leviPointTopology d.lQ' d.hlQ'
  let τ : SmoothRep.{0, u, v} ℂ (rationalPoints d.L') :=
    SmoothRep.pullback d.e
      ((leviJacquetFunctor d.p' d.l' d.r' d.hp' d.hr' d.hl' d.hmul').obj ρ)
  let B : SmoothRep.{0, u, max u v} ℂ (rationalPoints L) :=
    (leviInductionFunctor d.q' d.lQ' d.rQ' d.hq' d.hrQ' d.hlQ' d.hmulQ').obj τ
  obtain ⟨f⟩ := hs j
  have f' := f.app ρ
  dsimp only [Function.comp_apply, GeometricLemmaIntersectionDatum.pieceFunctor,
    Functor.comp_obj] at f'
  let β : (s.atObject ρ).smoothGradedObject j ≅ B := by
    apply ObjectProperty.isoMk
    change (s.graded j).obj ρ ≅ B.obj
    dsimp only [B, τ, d, SmoothRep.pullbackFunctor, SmoothRep.toRep,
      Function.comp_apply, Functor.comp_obj, ObjectProperty.ι_obj] at f' ⊢
    with_reducible exact f'
  have hpiece : SmoothRep.IsSubquotient σ B := hj.of_iso_right β
  have hfullQ : IsIso d.q' := by
    by_contra hproper
    exact hind k L hlQ.isConnectedReductive d.Q' d.L' d.U'
      d.q' d.lQ' d.rQ' d.hq' d.hlQ' d.hrQ' d.hmulQ' hproper τ σ hσ hpiece hσsc
  have hfullP : IsIso d.p' := by
    by_contra hproper
    have hJ := hρsc d.P' d.M' d.N' d.p' d.l' d.r' d.hp' d.hl' d.hr' d.hmul' hproper
    have hB : Subsingleton B := d.subsingleton_pieceFunctor_obj ρ hJ
    let : σ.representation.IsIrreducible := hσ
    let : Nontrivial σ :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ (rationalPoints L)) σ.representation.asModule
    obtain ⟨C, i, t, hi, ht⟩ := SmoothRep.isSubquotient_iff_exists.mp hpiece
    obtain ⟨a, b, hab⟩ := exists_pair_ne σ
    obtain ⟨a', rfl⟩ := ht a
    obtain ⟨b', rfl⟩ := ht b
    exact hab (congrArg (SmoothRep.hom t) (hi (hB.elim _ _)))
  have := hfullP
  have := hfullQ
  have hB : B.IsIrreducible := d.pieceFunctor_isIrreducible_of_isIso ρ hρ
  obtain ⟨isoSB⟩ := iso_of_irreducible_subquotient hσ hB hpiece
  let E := SmoothRep.equivOfIso isoSB
  let T : σ ≃ₗ[ℂ] ρ := E.toLinearEquiv.trans (d.fullPieceCarrierEquiv ρ)
  have hT (a : rationalPoints L) (x : σ) :
      T (σ.representation a x) =
        ρ.representation (rationalPoints.map d.fullIntersectionConjugation.hom a) (T x) :=
    (congrArg (d.fullPieceCarrierEquiv ρ)
      (Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap a x)).trans
      (d.fullPieceCarrierEquiv_representation ρ a (E x))
  refine ⟨(z (e j))⁻¹, d.fullIntersectionConjugation.symm, ?_, T.symm, ?_⟩
  · simpa only [Iso.symm_hom, G.innerIso_inv_hom] using
      d.fullIntersectionConjugation_inv_comp
  · intro a x
    apply T.injective
    rw [T.apply_symm_apply, hT, T.apply_symm_apply]
    rw [← pointMap_comp_apply, Iso.symm_hom, Iso.inv_hom_id]
    rfl

end Langlands.Aubert.General.RepresentedParabolic
