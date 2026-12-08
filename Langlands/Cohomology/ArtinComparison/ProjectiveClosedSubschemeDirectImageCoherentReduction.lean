import Langlands.Cohomology.ArtinComparison.ClosedImmersionModuleDirectImageReduction
import Langlands.Cohomology.ArtinComparison.ProjectiveClosedSubschemeDirectImageCoherent
import Langlands.Cohomology.ArtinComparison.PullbackOverOpens
import Langlands.Cohomology.ArtinComparison.ComplexClosedQuotient
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherenceClosure
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.OverFiniteFree
import StacksFrontier.AlgebraicGeometry.CoherentAbelian.Basic
import StacksFrontier.AlgebraicGeometry.ClosedImmersionCoherentImage.Basic
import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Coherent
import StacksFrontier.Topology.Sheaves.Modules.FiniteType

/-! # Reduction of coherent direct image to the structure sheaf -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Topology TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology
open SheafOfModules
open scoped ZeroObject

namespace Langlands.Cohomology.ArtinComparison

variable {X Y : Over (Spec (.of ℂ))}

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of direct image to the opens over `U` agrees with direct image on the
restricted sites of opens over `U` and its inverse image. -/
def complexModulePushforwardOverIso (i : X ⟶ Y)
    (M : SheafOfModules.{0} (complexHolomorphicRings X)) (U : Opens (complexPoints Y)) :
    ((complexModulePushforward i).obj M).over U ≅
      (pushforward (ringMapOverOpens (complexHolomorphicRingMap i) U)).obj
        (M.over ((Opens.map (complexPointMap i)).obj U)) :=
  Iso.refl _

private def complexModulePushforwardFreeOverIso (i : X ⟶ Y)
    (M : SheafOfModules.{0} (complexHolomorphicRings X)) (U : Opens (complexPoints Y))
    (d : ℕ) (b : free (Fin d) ≅ M.over ((Opens.map (complexPointMap i)).obj U)) :
    ((complexModulePushforward i).obj M).over U ≅
      (∐ fun _ : Fin d => (complexModulePushforward i).obj
        (unit (complexHolomorphicRings X))).over U := by
  let V := (Opens.map (complexPointMap i)).obj U
  let D := pushforward.{0} (ringMapOverOpens (complexHolomorphicRingMap i) U)
  let G := (complexModulePushforward i).obj (unit (complexHolomorphicRings X))
  let freeIso : free (R := (complexHolomorphicRings X).over V) (Fin d) ≅
      ∐ fun _ : Fin d => unit ((complexHolomorphicRings X).over V) :=
    (colimit.isoColimitCocone ⟨_, isColimitFreeCofan (Fin d)⟩).symm
  let unitIso : D.obj (unit ((complexHolomorphicRings X).over V)) ≅ G.over U :=
    D.mapIso (Stacks.SheafOfModules.FiniteTypeKernel.unitOverIso V) ≪≫
      (complexModulePushforwardOverIso i (unit (complexHolomorphicRings X)) U).symm
  exact complexModulePushforwardOverIso i M U ≪≫ D.mapIso (b.symm ≪≫ freeIso) ≪≫
    PreservesCoproduct.iso D _ ≪≫
    HasColimit.isoOfNatIso
      (Discrete.natIso (G := Discrete.functor fun _ : Fin d => G.over U) fun _ => unitIso) ≪≫
    (PreservesCoproduct.iso (overFunctor (complexHolomorphicRings Y) U)
      fun _ : Fin d => G).symm

set_option backward.isDefEq.respectTransparency.types false in
private theorem isZero_complexModulePushforward_over_of_preimage_eq_bot (i : X ⟶ Y)
    (M : SheafOfModules.{0} (complexHolomorphicRings X)) (U : Opens (complexPoints Y))
    (hU : (Opens.map (complexPointMap i)).obj U = ⊥) :
    IsZero (((complexModulePushforward i).obj M).over U) := by
  rw [IsZero.iff_id_eq_zero]
  ext W x
  have hW : (Opens.map (complexPointMap i)).obj W.unop.left = ⊥ := by
    rw [eq_bot_iff, ← hU]
    exact fun _ hx => W.unop.hom.le hx
  have hs : Subsingleton (M.val.obj (op ((Opens.map (complexPointMap i)).obj W.unop.left))) :=
    AddCommGrpCat.subsingleton_of_isZero
      (TopCat.Sheaf.isTerminalOfEqEmpty ((toSheaf _).obj M) hW).isZero
  exact hs.elim _ _

set_option backward.isDefEq.respectTransparency.types false in
/-- For a closed immersion, coherence of the direct image of the holomorphic structure
sheaf implies coherence of the direct image of every finite locally free holomorphic module. -/
theorem isCoherent_complexModulePushforward_of_unit (i : X ⟶ Y) [IsClosedImmersion i.left]
    (hG : ((complexModulePushforward i).obj (unit (complexHolomorphicRings X))).IsCoherent)
    (M : SheafOfModules.{0} (complexHolomorphicRings X)) (hM : IsFiniteLocallyFreeModule M) :
    ((complexModulePushforward i).obj M).IsCoherent := by
  classical
  let G := (complexModulePushforward i).obj (unit (complexHolomorphicRings X))
  let N := (complexModulePushforward i).obj M
  have hclosed : IsClosedEmbedding (complexPointMap i) :=
    isClosedEmbedding_schemeClosedPointMap ℂ (S := ℂ) i
  have hlocal (y : complexPoints Y) :
      ∃ U : Opens (complexPoints Y), y ∈ U ∧
        ∃ P : SheafOfModules.{0} (complexHolomorphicRings Y),
          Stacks.SheafOfModules.IsCoherent P ∧ Nonempty (N.over U ≅ P.over U) := by
    by_cases hy : y ∈ Set.range (complexPointMap i)
    · obtain ⟨x, rfl⟩ := hy
      obtain ⟨V, hx, d, ⟨b⟩⟩ := hM x
      obtain ⟨O, hO, hOV⟩ := hclosed.isInducing.isOpen_iff.mp V.isOpen
      let U : Opens (complexPoints Y) := ⟨O, hO⟩
      have hVU : (Opens.map (complexPointMap i)).obj U = V := Opens.ext hOV
      have hxU : complexPointMap i x ∈ U := by
        change x ∈ (Opens.map (complexPointMap i)).obj U
        rwa [hVU]
      have b' : free (Fin d) ≅ M.over ((Opens.map (complexPointMap i)).obj U) := by
        rw [hVU]
        exact b
      exact ⟨U, hxU, ∐ fun _ : Fin d => G, Stacks.SheafOfModules.isCoherent_sigma _
        fun _ => CoherentAbelian.isCoherent_iff_stacksIsCoherent.mp hG,
        ⟨complexModulePushforwardFreeOverIso i M U d b'⟩⟩
    · let U : Opens (complexPoints Y) := ⟨_, hclosed.isClosed_range.isOpen_compl⟩
      have hU : (Opens.map (complexPointMap i)).obj U = ⊥ := by
        rw [eq_bot_iff]
        exact fun x hx => (hx ⟨x, rfl⟩).elim
      refine ⟨U, hy, 0, Stacks.SheafOfModules.isCoherent_of_isZero (isZero_zero _), ⟨?_⟩⟩
      exact (isZero_complexModulePushforward_over_of_preimage_eq_bot i M U hU).iso
        ((overFunctor (complexHolomorphicRings Y) U).map_isZero (isZero_zero _))
  choose U hU P hP e using hlocal
  have hcover : (Opens.grothendieckTopology (complexPoints Y)).CoversTop U := by
    refine (Opens.coversTop_iff _ _).2 (TopologicalSpace.IsOpenCover.mk ?_)
    ext y
    simpa using ⟨y, hU y⟩
  apply CoherentAbelian.isCoherent_iff_stacksIsCoherent.mpr
  refine Stacks.SheafOfModules.isCoherent_of_coversTop_of_mono N U hcover P hP ?_
    (fun y => (e y).some.hom) (fun y => inferInstance)
  intro y
  have : Stacks.SheafOfModules.IsCoherent (P y) := hP y
  have : (P y).IsFiniteType := Stacks.SheafOfModules.IsCoherent.isFiniteType
  have : ((P y).over (U y)).IsFiniteType :=
    Stacks.SheafOfModules.isFiniteType_over_of_isFiniteType (U y)
  exact Stacks.SheafOfModules.isFiniteType_of_iso (e y).some.symm

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
private def complexModuleAnalytificationUnitIso (P : Over (Spec (.of ℂ))) :
    (complexModuleAnalytification P).obj (unit P.left.ringCatSheaf) ≅
      unit (complexHolomorphicRings P) :=
  RingedSpaceModuleAdjunction.modulePullbackObjUnitIso (complexAnalytificationMap P)

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
private theorem isCoherent_analytification_quotient_unit (P : Over (Spec (.of ℂ)))
    {Q : P.left.Modules} (p : unit P.left.ringCatSheaf ⟶ Q) [Epi p]
    [(kernel p).IsFiniteType] (hO : (unit (complexHolomorphicRings P)).IsCoherent) :
    ((complexModuleAnalytification P).obj Q).IsCoherent := by
  let a := complexModuleAnalytification P
  have : a.IsLeftAdjoint := (complexModuleAnalytificationAdjunction P).isLeftAdjoint
  have : (complexModuleAnalytificationRightAdjoint P).Additive :=
    ⟨by intros; ext; rfl⟩
  have : a.Additive := (complexModuleAnalytificationAdjunction P).left_adjoint_additive
  let S := (ShortComplex.kernelSequence p).map a
  have hS : S.Exact := by
    apply ShortComplex.exact_of_g_is_cokernel S
    exact (CokernelCofork.isColimitMapCoconeEquiv
      (CokernelCofork.ofπ p (kernel.condition p)) a).1
      (isColimitOfPreserves a (Abelian.epiIsCokernelOfKernel
        (KernelFork.ofι (kernel.ι p) (kernel.condition p)) (kernelIsKernel p)))
  have hL : Epi (kernel.lift S.g S.f S.zero) := hS.epi_kernelLift
  have hfinite : S.X₁.IsFiniteType :=
    AlgebraicGeometry.SheafOfModules.pullback_isFiniteType (complexAnalytificationMap P) (kernel p)
  have hker : (kernel S.g).IsFiniteType :=
    Stacks.SheafOfModules.isFiniteType_of_epi' (kernel.lift S.g S.f S.zero)
  have h₂ : Stacks.SheafOfModules.IsCoherent S.X₂ :=
    (Stacks.SheafOfModules.coherentModules (complexHolomorphicRings P)).prop_of_iso
      (complexModuleAnalytificationUnitIso P).symm
      (CoherentAbelian.stacksIsCoherent_of_isCoherent hO)
  have h₁ : Stacks.SheafOfModules.IsCoherent (kernel S.g) :=
    Stacks.SheafOfModules.isCoherent_of_mono (kernel.ι S.g)
  have hshort : (ShortComplex.kernelSequence S.g).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact _
      mono_f := inferInstance
      epi_g := inferInstanceAs (Epi (a.map p)) }
  exact CoherentAbelian.isCoherent_of_stacksIsCoherent
    (Stacks.SheafOfModules.isCoherent_X₃_of_shortExact hshort h₁ h₂)

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
private theorem isCoherent_complexModulePushforward_unit_of_vanishingGerms
    (hNS : ClosedImmersionVanishingGermsStatement) {P : Over (Spec (.of ℂ))}
    [IsReduced X.left] [LocallyOfFiniteType P.hom] (i : X ⟶ P) [IsClosedImmersion i.left]
    (hO : (unit (complexHolomorphicRings P)).IsCoherent) :
    ((complexModulePushforward i).obj (unit (complexHolomorphicRings X))).IsCoherent := by
  have hP : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian P.hom
  have hX : IsLocallyNoetherian X.left := isLocallyNoetherian_of_isClosedImmersion i.left
  let Q := (Scheme.Modules.pushforward i.left).obj (unit X.left.ringCatSheaf)
  let p : unit P.left.ringCatSheaf ⟶ Q := ClosedImmersionCoherentImage.unitToPushforwardUnit i.left
  have hp : Epi p := ClosedImmersionCoherentImage.epi_unitToPushforwardUnit i.left
  have hQ : Stacks.SheafOfModules.IsCoherent Q :=
    CoherentAbelian.stacksIsCoherent_of_isCoherent
      (ClosedImmersionCoherentImage.isCoherent_pushforward_unit i.left)
  have hfinite : (unit P.left.ringCatSheaf).IsFiniteType :=
    (Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent P.left).isFiniteType
  have hker : (kernel p).IsFiniteType :=
    Stacks.SheafOfModules.isFiniteType_kernel_of_isCoherent p
  have hQan := isCoherent_analytification_quotient_unit P p hO
  have he : IsIso ((complexModuleDirectImageComparison i).app (unit X.left.ringCatSheaf)) :=
    closedImmersionModuleDirectImageComparison_of_vanishingGerms hNS X P i inferInstance _
      (Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X.left)
  let e := asIso ((complexModuleDirectImageComparison i).app (unit X.left.ringCatSheaf)) ≪≫
    (complexModulePushforward i).mapIso (complexModuleAnalytificationUnitIso X)
  exact CoherentAbelian.isCoherent_of_stacksIsCoherent
    ((Stacks.SheafOfModules.coherentModules (complexHolomorphicRings P)).prop_of_iso e
      (CoherentAbelian.stacksIsCoherent_of_isCoherent hQan))

/-- Oka coherence on complex projective space and the analytic Nullstellensatz for
reduced closed immersions imply coherence of extension by zero of holomorphic vector bundles
on reduced closed subschemes of projective space. -/
theorem projectiveClosedSubschemeDirectImageCoherent_of_oka_of_vanishingGerms
    (hO : ∀ n : ℕ, (unit
      (complexHolomorphicRings (complexProjectiveSpace n complexBasePoint))).IsCoherent)
    (hNS : ClosedImmersionVanishingGermsStatement) :
    ProjectiveClosedSubschemeDirectImageCoherentStatement := by
  intro n X _ i hi M hM
  have : LocallyOfFiniteType (complexProjectiveSpace n complexBasePoint).hom := by
    change LocallyOfFiniteType ((projectiveSpaceOver n (Spec (.of ℂ)) ↘ _) ≫ 𝟙 _)
    rw [Category.comp_id]
    exact (isProper_projectiveSpaceOver n (Spec (.of ℂ))).toLocallyOfFiniteType
  exact isCoherent_complexModulePushforward_of_unit i
    (isCoherent_complexModulePushforward_unit_of_vanishingGerms hNS i (hO n)) M hM

end Langlands.Cohomology.ArtinComparison
