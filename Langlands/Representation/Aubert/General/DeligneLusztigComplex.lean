import Langlands.Representation.Aubert.General.TerminalCokernelTransport
import Langlands.Representation.Category.ExactInclusion
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The signed induction–Jacquet diagram as a cochain complex -/

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Aubert.General.Complex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uI uG uV
variable {ι : Type uI} [LinearOrder ι] [Fintype ι]
variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
variable (P M U : Finset ι → Subgroup G)
variable (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
variable (hclosed : ∀ s, IsClosed (U s : Set G))
variable (hδ : ∀ s, IsUnimodularModulus (U s) (hclosed s))
variable (hP : Antitone P) (hU : Monotone U)

/-- The complex in removed-root grading, with the given order on roots. -/
def cochain (X : SmoothRep.{0, uG, max uG uV} ℂ G) :
    CochainComplex (SmoothRep.{0, uG, max uI uG uV} ℂ G) ℕ :=
  CochainComplex.of (fun q => (degreeFunctor.{uI,uG,uV} P M U h hclosed hδ hP hU q).obj X)
    (fun q => (differentialNat.{uI,uG,uV} P M U h hclosed hδ hP hU q).app X) (fun q => by
      apply SmoothRep.toRep.map_injective
      apply Rep.hom_ext
      exact differential_square P M U h hclosed hδ hP hU X q)

theorem cochain_d (X : SmoothRep.{0, uG, max uG uV} ℂ G) (q : ℕ) :
    (cochain P M U h hclosed hδ hP hU X).d q (q + 1) =
      (differentialNat.{uI,uG,uV} P M U h hclosed hδ hP hU q).app X :=
  CochainComplex.of_d (fun j => (degreeFunctor.{uI,uG,uV} P M U h hclosed hδ hP hU j).obj X)
    (fun j => (differentialNat.{uI,uG,uV} P M U h hclosed hδ hP hU j).app X) q

theorem cochain_incoming (X : SmoothRep.{0, uG, max uG uV} ℂ G) (q : ℕ) :
    (cochain P M U h hclosed hδ hP hU X).d (q - 1) q =
      (incomingDifferentialNat.{uI,uG,uV} P M U h hclosed hδ hP hU q).app X := by
  cases q with
  | zero => exact (cochain P M U h hclosed hδ hP hU X).shape 0 0 (by simp)
  | succ q => exact cochain_d P M U h hclosed hδ hP hU X q

/-- All smooth intertwiners give cochain maps. -/
def cochainFunctor : (SmoothRep.{0, uG, max uG uV} ℂ G) ⥤
    CochainComplex (SmoothRep.{0, uG, max uI uG uV} ℂ G) ℕ where
  obj := cochain.{uI,uG,uV} P M U h hclosed hδ hP hU
  map {X Y} f := CochainComplex.ofHom
    (fun q => (degreeFunctor.{uI,uG,uV} P M U h hclosed hδ hP hU q).map f) (fun q => by
      rw [cochain_d, cochain_d]
      exact (differentialNat.{uI,uG,uV} P M U h hclosed hδ hP hU q).naturality f)
  map_id X := by
    apply HomologicalComplex.hom_ext
    intro q
    exact (degreeFunctor.{uI,uG,uV} P M U h hclosed hδ hP hU q).map_id X
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro q
    exact (degreeFunctor.{uI,uG,uV} P M U h hclosed hδ hP hU q).map_comp f g

private theorem prev_eq_sub (q : ℕ) : (ComplexShape.up ℕ).prev q = q - 1 := by
  cases q <;> simp

/-- A concrete kernel computation suffices to establish categorical vanishing. -/
theorem isZero_cochain_homology (X : SmoothRep.{0, uG, max uG uV} ℂ G) (q : ℕ)
    (he : LinearMap.ker (differential P M U h hclosed hδ hP hU X q).toLinearMap =
      boundary P M U h hclosed hδ hP hU X q) :
    IsZero ((cochain P M U h hclosed hδ hP hU X).homology q) := by
  apply ((cochain P M U h hclosed hδ hP hU X).exactAt_iff_isZero_homology q).mp
  apply ((cochain P M U h hclosed hδ hP hU X).exactAt_iff' (q - 1) q (q + 1) (prev_eq_sub q) (by simp)).mpr
  apply (SmoothRep.toRep ⋙ forget₂ (Rep.{max uI uG uV} ℂ G) (ModuleCat ℂ)).reflects_exact_of_faithful
  apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
  change LinearMap.range (SmoothRep.hom ((cochain P M U h hclosed hδ hP hU X).d (q - 1) q)).toLinearMap =
    LinearMap.ker (SmoothRep.hom ((cochain P M U h hclosed hδ hP hU X).d q (q + 1))).toLinearMap
  rw [cochain_incoming, cochain_d]
  exact (incomingDifferentialNat_range P M U h hclosed hδ hP hU X q).trans he.symm

private theorem cochain_d_proj (X : SmoothRep.{0, uG, max uG uV} ℂ G) (q : ℕ) :
    (cochain P M U h hclosed hδ hP hU X).d (q - 1) q ≫
      (terminalProjectionNat.{uI,uG,uV} P M U h hclosed hδ hP hU q).app X = 0 := by
  rw [cochain_incoming]
  cases q with
  | zero => exact zero_comp
  | succ q =>
    apply SmoothRep.toRep.map_injective
    apply Rep.hom_ext
    exact terminalProjection_comp_differential P M U h hclosed hδ hP hU X q

private def projectionIsCokernel (X : SmoothRep.{0, uG, max uG uV} ℂ G) (q : ℕ) :
    IsColimit (CokernelCofork.ofπ ((terminalProjectionNat.{uI,uG,uV} P M U h hclosed hδ hP hU q).app X)
      (cochain_d_proj P M U h hclosed hδ hP hU X q)) := by
  let S := ShortComplex.mk _ _ (cochain_d_proj P M U h hclosed hδ hP hU X q)
  have : Epi S.g := (SmoothRep.epi_iff_surjective _).mpr
    (terminalProjection_surjective P M U h hclosed hδ hP hU X q)
  have he : S.Exact := by
    apply (SmoothRep.toRep ⋙ forget₂ (Rep.{max uI uG uV} ℂ G) (ModuleCat ℂ)).reflects_exact_of_faithful
    apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
    change LinearMap.range (SmoothRep.hom ((cochain P M U h hclosed hδ hP hU X).d (q - 1) q)).toLinearMap =
      LinearMap.ker (SmoothRep.hom ((terminalProjectionNat.{uI,uG,uV} P M U h hclosed hδ hP hU q).app X)).toLinearMap
    rw [cochain_incoming]
    exact incomingDifferentialNat_exact P M U h hclosed hδ hP hU X q
  exact he.gIsCokernel

/-- The actual quotient by boundaries is the opcycles object, even away from
terminal degree. -/
def opcyclesIsoTerminal (X : SmoothRep.{0, uG, max uG uV} ℂ G) (q : ℕ) :
    (cochain P M U h hclosed hδ hP hU X).opcycles q ≅
      (terminalFunctor.{uI,uG,uV} P M U h hclosed hδ hP hU q).obj X :=
  ((cochain P M U h hclosed hδ hP hU X).opcyclesIsCokernel _ q (prev_eq_sub q)).coconePointUniqueUpToIso
    (projectionIsCokernel P M U h hclosed hδ hP hU X q)

@[reassoc]
theorem p_opcyclesIsoTerminal (X : SmoothRep.{0, uG, max uG uV} ℂ G) (q : ℕ) :
    (cochain P M U h hclosed hδ hP hU X).pOpcycles q ≫
      (opcyclesIsoTerminal P M U h hclosed hδ hP hU X q).hom =
      (terminalProjectionNat.{uI,uG,uV} P M U h hclosed hδ hP hU q).app X :=
  ((cochain P M U h hclosed hδ hP hU X).opcyclesIsCokernel _ q (prev_eq_sub q)).comp_coconePointUniqueUpToIso_hom
    (projectionIsCokernel P M U h hclosed hδ hP hU X q) WalkingParallelPair.one

/-- On any full subcategory where the next term vanishes, the comparison
with the retained quotient is natural. -/
def cohomologyIsoTerminal (q : ℕ) (Q : ObjectProperty (SmoothRep.{0,uG,max uG uV} ℂ G))
    (hz : ∀ X, Q X → Subsingleton (degreeObject P M U h hclosed X (q + 1))) :
    Q.ι ⋙ cochainFunctor.{uI,uG,uV} P M U h hclosed hδ hP hU ⋙
        homologyFunctor _ _ q ≅ Q.ι ⋙ terminalFunctor.{uI,uG,uV} P M U h hclosed hδ hP hU q := by
  let F := cochainFunctor.{uI,uG,uV} P M U h hclosed hδ hP hU
  have hd (X : Q.FullSubcategory) : (F.obj X.obj).d q (q + 1) = 0 := by
    have : Subsingleton ((F.obj X.obj).X (q + 1)) := hz X.obj X.property
    ext x
    exact Subsingleton.elim _ _
  refine NatIso.ofComponents (fun X =>
    ((F.obj X.obj).isoHomologyι q (q + 1) (by simp) (hd X)) ≪≫
      opcyclesIsoTerminal P M U h hclosed hδ hP hU X.obj q) ?_
  intro X Y f
  let e (Z : Q.FullSubcategory) := opcyclesIsoTerminal P M U h hclosed hδ hP hU Z.obj q
  let T := terminalFunctor.{uI,uG,uV} P M U h hclosed hδ hP hU q
  change homologyMap (F.map f.hom) q ≫ (F.obj Y.obj).homologyι q ≫ (e Y).hom =
    ((F.obj X.obj).homologyι q ≫ (e X).hom) ≫ T.map f.hom
  rw [homologyι_naturality_assoc, Category.assoc]
  apply congrArg ((F.obj X.obj).homologyι q ≫ ·)
  apply (cancel_epi ((F.obj X.obj).pOpcycles q)).mp
  rw [p_opcyclesMap_assoc]
  dsimp only [e, F, cochainFunctor]
  rw [p_opcyclesIsoTerminal, p_opcyclesIsoTerminal_assoc]
  exact (terminalProjectionNat P M U h hclosed hδ hP hU q).naturality f.hom

end Langlands.Aubert.General.Complex
