import Langlands.Stabilization.Descent.ParticularInclusion
import Langlands.Endoscopy.MW.EndoscopicDescentProof
import Langlands.Endoscopy.MW.MatrixDominantProof
import Langlands.Endoscopy.MW.MatrixAlignmentProof
import Langlands.Endoscopy.MW.MatrixWeylProof
import Langlands.Endoscopy.MW.StarNormProof
import Langlands.Endoscopy.MW.SemiCentreProof
import Langlands.Stabilization.StandardModel.MatrixClosureReductive

/-! # The strict torus norm for the full extension fixed by the pinned twist -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 2200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent
open Endoscopy Ngo GroupScheme Endoscopy.Generic Endoscopy.Data Endoscopy.Parameter
open Endoscopy.LocalDuality Endoscopy.TransferFactor Endoscopy.Nonstandard
open Endoscopy.MW Endoscopy.MW.CentralFibre
open Elliptic.QuasiSplitRealization GroupScheme.GaloisPointComparison
open ParticularInclusion

namespace ParticularTarget
attribute [local instance] geometricAffine SplitPinning.towerAffine SplitPinning.towerFiniteType
open private Langlands.Endoscopy.MW.MatrixRealization.finiteStar from
  Langlands.Endoscopy.MW.MatrixTripletProof
open private Langlands.Endoscopy.MW.EndoscopicDescent.realize from
  Langlands.Endoscopy.MW.EndoscopicDescentProof

variable {k : Type} [Field k] [CharZero k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {d : GaloisPinningData k (AlgebraicClosure k) G}
  {θ : G ≅ G} {W : Type} [Group W] [TopologicalSpace W]
  {ρ : W →ₜ* Gal(AlgebraicClosure k/k)}

/-- Descend an individual action killed by the kernel of the ambient star action. -/
private theorem factorStar (d : GaloisPinningData k (AlgebraicClosure k) G)
    (hd : DenseRange ρ) {A : Type} [Group A] (f : W →* A)
    (hf : ∀ w, pinningStar d (ρ w) = 1 → f w = 1) :
    ∃ (K : FiniteGaloisIntermediateField k (AlgebraicClosure k)) (t : Gal(K/k) →* A),
      ∀ w, t ((ρ w).restrictNormal K) = f w := by
  obtain ⟨-, U, ho, hu⟩ := Langlands.Endoscopy.MW.MatrixRealization.finiteStar d
  let q := (pinningStar d).rangeRestrict
  let r := q.comp ρ.toMonoidHom
  have hr : Function.Surjective r := by
    rintro ⟨_, σ, rfl⟩
    have hopen := ho.preimage (show Continuous
      (fun τ : Gal(AlgebraicClosure k/k) => σ * τ⁻¹) from continuous_const.mul continuous_inv)
    obtain ⟨w, hw⟩ := hd.exists_mem_open hopen ⟨σ, by simp⟩
    have he : pinningStar d (σ * (ρ w)⁻¹) = 1 := hu hw
    rw [map_mul, map_inv, mul_inv_eq_one] at he
    exact ⟨w, Subtype.ext he.symm⟩
  have hker : r.ker ≤ f.ker := fun w hw => hf w (congrArg Subtype.val (MonoidHom.mem_ker.mp hw))
  let e := r.liftOfSurjective hr ⟨f, hker⟩
  have he : U ≤ (e.comp q).ker := by
    intro σ hσ
    have h : q σ = 1 := Subtype.ext (hu hσ)
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, h, map_one]
  obtain ⟨K, t, ht⟩ := exists_finiteStage (e.comp q)
    (Filter.mem_of_superset (ho.mem_nhds U.one_mem) he)
  refine ⟨K, t, fun w => (ht (ρ w)).trans ?_⟩
  exact r.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hr) ⟨f, hker⟩ w

open Elliptic.DualModelConstruction in
private theorem complements {n : ℕ} {A : GroupScheme (Spec (CommRingCat.of ℂ))}
    (hA : IsConnectedReductive A) (R : MatrixRepresentation A (Fin n)) :
    HasStableComplements R.rationalMatrix.range := by
    intro V hV
    have hss := reductiveCharZeroSemisimplicityStatement ℂ A
      hA.isPseudoReductive (Fin n) R
    let σ : Subrepresentation R.rationalRepresentation :=
      ⟨V, fun g v hv => by
        rw [MatrixRepresentation.rationalRepresentation_apply]
        exact hV _ ⟨g, rfl⟩ v hv⟩
    obtain ⟨τ, hτ⟩ := exists_isCompl σ
    refine ⟨τ.toSubmodule, ?_, ?_⟩
    · have h1 := congrArg Subrepresentation.toSubmodule hτ.inf_eq_bot
      have h2 := congrArg Subrepresentation.toSubmodule hτ.sup_eq_top
      rw [Subrepresentation.toSubmodule_inf] at h1
      rw [Subrepresentation.toSubmodule_sup] at h2
      exact ⟨disjoint_iff.mpr h1, codisjoint_iff.mpr h2⟩
    · rintro _ ⟨g, rfl⟩ w hw
      have := τ.apply_mem_toSubmodule g hw
      rwa [MatrixRepresentation.rationalRepresentation_apply] at this

open Elliptic.DualModelConstruction in
private theorem reductiveRange {n : ℕ} (B : Subgroup (ComplexGL n)) (hc : HasStableComplements B) :
    NoNormalUnipotents B := by
  intro N hN huni
  let U := N.map B.subtype
  have hle : U ≤ B := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hun : ∀ g ∈ U, IsNilpotent (g.val - 1) := by rintro _ ⟨x, hx, rfl⟩; exact huni x hx
  have hn : ∀ g ∈ B, ∀ u ∈ U, g * u * g⁻¹ ∈ U := by
    rintro g hg _ ⟨x, hx, rfl⟩
    exact ⟨_, hN.conj_mem x hx ⟨g, hg⟩, rfl⟩
  have hall := eq_one_of_unipotent_normalized B hc U hle hn hun
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  apply Subtype.ext
  exact hall (B.subtype g) ⟨g, hg, rfl⟩

variable (C : MatrixChart d ρ θ) {a : W → ComplexGL C.L.n} (D : EndoscopicDatum C.L a)

/-- The section of the ambient chart acts on the connected centralizer.
Only this action has to descend to a finite Galois group. -/
private theorem realize (hd : DenseRange ρ) (hk : ∀ w, pinningStar d (ρ w) = 1 → C.σ w = 1)
    (hm : ∀ w, (C.σ w, w) ∈ D.group) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of k))) (_ : IsAffineHom H.X.hom)
      (_ : LocallyOfFiniteType H.X.hom), IsQuasiSplit H ∧
      ∃ d' : GaloisPinningData k (AlgebraicClosure k) H,
        IsRationalSplitting d' ∧ RealizesMatrixAction d' ρ D.matrixLGroup := by
  have ha : StandardModel.Algebraic C.L.dual := by
    rw [C.dual_eq]
    exact StandardModel.MatrixClosure.algebraic_range C.R C.closed
  have hu : NoNormalUnipotents C.L.dual := by
    rw [C.dual_eq]
    exact reductiveRange _ (complements (complexPin (pinningDatum d)).isConnectedReductive C.R)
  obtain ⟨ha', hu', -⟩ := twistedMatrixCentralizer.2 C.L.dual ha C.L.connected hu D.s
    (fun _ hg => D.s_conj_mem_dual hg) D.semisimple D.dual D.dual_eq
  obtain ⟨A, R, hA, hR, hr⟩ := exists_matrixGroup D.matrixLGroup ha' hu'
  have := hA.isAffineHom
  have := hA.smooth
  obtain ⟨T, i, hi, hT⟩ := exists_isMaximalTorus_isSplitTorus_of_isSepClosed A
  obtain ⟨p⟩ := splitPinningExistence ℂ A hA T hT i hi
  obtain ⟨π, -, -, -, hp⟩ := matrixOuter p R hR
  let N := Subgroup.normalizer (R.rationalMatrix.range : Set (ComplexGL D.matrixLGroup.n))
  let u : W →* N := C.σ.codRestrict N
    (fun w => by unfold N; rw [hr]; exact mem_normalizer_dual (L := D.matrixLGroup) (hm w))
  have hker (w : W) (hw : pinningStar d (ρ w) = 1) : (π.comp u) w = 1 := by
    have he : u w = 1 := Subtype.ext (hk w hw)
    rw [MonoidHom.comp_apply, he, map_one]
  obtain ⟨K, t, ht⟩ := factorStar d hd (π.comp u) hker
  obtain ⟨H, hH, hft, hqs, -, hgeo⟩ := quasiSplitDual K.toIntermediateField p t
  obtain ⟨d', hd'⟩ := EndoscopicDescent.rational_geometric hqs
  refine ⟨H, hH, hft, hqs, d', hd',
    Langlands.Endoscopy.MW.EndoscopicDescent.realize D.matrixLGroup p R hR hr d' ρ _ (hgeo d') ?_⟩
  intro w
  obtain ⟨x, hx⟩ := (hp (u w) _).mp (ht w).symm
  have hx' : R.rationalMatrix x ∈ D.matrixLGroup.dual := by rw [← hr]; exact ⟨x, rfl⟩
  change (R.rationalMatrix x, (1 : W)) ∈ D.group at hx'
  let m : ComplexGL C.L.n := R.rationalMatrix x
  refine ⟨m * C.σ w, ?_, hx⟩
  have hh : (m * C.σ w, (1 : W) * w) ∈ D.group := D.group.mul_mem hx' (hm w)
  rwa [one_mul] at hh

/-- The sum of positive coroots is a single regular cocharacter fixed by
all the pinned automorphisms, including the twist and all the Weil lifts. -/
private theorem regularFixed {A : GroupScheme (Spec (CommRingCat.of ℂ))}
    [IsAffineHom A.X.hom] (p : SplitPinning A) :
    ∃ ν : cocharacterLattice p.torus, IsRegularCocharacter p.inclusion ν ∧
      ∀ b : p.Iso p, ν ≫ b.torusIso.hom = ν := by
  classical
  let := Fintype.ofFinite p.rootIndex
  let := p.isReduced
  let ν := BasedBorelExponent.positiveCorootSum p.rootDatum p.base
  refine ⟨ν, ?_, fun b => ?_⟩
  · intro α hα
    rw [← p.isRootDatum.2.1] at hα
    obtain ⟨i, rfl⟩ := hα
    rw [← p.isRootDatum.1]
    exact BasedBorelExponent.pairing_root_positiveCorootSum_ne_zero p.rootDatum p.base i
  obtain ⟨e, -, he⟩ := exists_rootDatumEquiv_of_torusCompatibleIso
    p.isConnectedReductive p.isConnectedReductive p.isSplitTorus p.isSplitTorus
    p.isMaximalTorus p.isMaximalTorus b.groupIso b.torusIso b.square p.isRootDatum p.isRootDatum
  have hidx (i : p.rootIndex) : e.indexEquiv.symm i = b.indexEquiv i := by
    apply p.rootDatum.coroot.injective
    rw [← RootPairing.Hom.coroot_coweightMap_apply _ _ i e.toHom, he]
    exact b.coroot_eq i
  have hb (i : p.rootIndex) : i ∈ p.base.support ↔ e.indexEquiv i ∈ p.base.support := by
    rw [b.simple_iff (e.indexEquiv i), ← hidx, Equiv.symm_apply_apply]
  exact (he ν).symm.trans (BasedBorelExponent.positiveCorootSum_coweightMap p.base p.base e hb)

private theorem centralizes {A : GroupScheme (Spec (CommRingCat.of ℂ))} {n : ℕ}
    (R : MatrixRepresentation A (Fin n)) (g : ComplexGL n) (b : A ≅ A)
    (hb : ∀ y, g * R.rationalMatrix y * g⁻¹ = R.rationalMatrix (rationalPoints.map b.hom y))
    (i : (Gm (Spec (CommRingCat.of ℂ))).toGrp ⟶ A) (hi : i ≫ b.hom = i) :
    g ∈ Subgroup.centralizer (Set.range (R.restrict i).rationalMatrix) := by
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨z, rfl⟩
  symm
  apply mul_inv_eq_iff_eq_mul.mp
  rw [MatrixRepresentation.rationalMatrix_restrict, hb, rationalPoints.map_apply,
    Category.assoc, ← Grp.comp_hom_hom, hi]

private theorem pinnedCentralizes {A : GroupScheme (Spec (CommRingCat.of ℂ))}
    [IsAffineHom A.X.hom] {n : ℕ} (p : SplitPinning A) (R : MatrixRepresentation A (Fin n))
    (ν : cocharacterLattice p.torus) (hν : ∀ b : p.Iso p, ν ≫ b.torusIso.hom = ν)
    (g : ComplexGL n) (b : p.Iso p)
    (hb : ∀ y, g * R.rationalMatrix y * g⁻¹ = R.rationalMatrix (rationalPoints.map b.groupIso.hom y)) :
    g ∈ Subgroup.centralizer (Set.range ((R.restrict p.inclusion).restrict
      (CommGroupScheme.groupHom ν)).rationalMatrix) := by
  rw [MatrixRepresentation.restrict_comp]
  apply centralizes R g b.groupIso hb
  rw [Category.assoc, b.square, ← Category.assoc]
  exact congrArg (fun v : cocharacterLattice p.torus => CommGroupScheme.groupHom v ≫ p.inclusion) (hν b)

open private Langlands.Endoscopy.MW.MatrixAlignment.regular
  Langlands.Endoscopy.MW.MatrixAlignment.maximal Langlands.Endoscopy.MW.MatrixAlignment.equalities
  Langlands.Endoscopy.MW.MatrixAlignment.sub Langlands.Endoscopy.MW.MatrixAlignment.abelian from
  Langlands.Endoscopy.MW.MatrixAlignmentProof
open private Langlands.Endoscopy.MW.MatrixWeyl.restrict_action
  Langlands.Endoscopy.MW.MatrixWeyl.approximate from Langlands.Endoscopy.MW.MatrixWeylProof

variable {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  [LocallyOfFiniteType H.X.hom] (d' : GaloisPinningData k (AlgebraicClosure k) H)

omit [TopologicalSpace W] in
/-- Two lifts over the same element that centralize a regular subgroup
have the same conjugation action on the ambient torus. -/
private theorem sameAction {M : Type} [Group M] (U : Subgroup (M × W))
    (A Z : Subgroup M) (hA : A ≤ Subgroup.centralizer (A : Set M))
    (hr : ∀ m, (m, (1 : W)) ∈ U → m ∈ Subgroup.centralizer (Z : Set M) → m ∈ A)
    {g s : M} {w : W} (hg : (g, w) ∈ U) (hs : (s, w) ∈ U)
    (hg' : g ∈ Subgroup.centralizer (Z : Set M)) (hs' : s ∈ Subgroup.centralizer (Z : Set M))
    (y : M) (hy : y ∈ A) : s * y * s⁻¹ = g * y * g⁻¹ := by
  have hu : (g⁻¹ * s, (1 : W)) ∈ U := by simpa using U.mul_mem (U.inv_mem hg) hs
  have hm := hr _ hu (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg') hs')
  have hc := Subgroup.mem_centralizer_iff.mp (hA hm) _ hy
  calc
    _ = g * (g⁻¹ * s * y) * s⁻¹ := by group
    _ = _ := by rw [← hc]; group

omit [LocallyOfFiniteType H.X.hom] in
private theorem normAtOne (hz : D.s = C.L.twist)
    (S : MatrixRepresentation (DualGroup d') (Fin C.L.n)) (hS : IsClosedSubgroup S)
    (he : (realizedTorus S).rationalMatrix.range = (realizedTorus C.R).rationalMatrix.range ⊓ D.dual)
    (hc : (realizedTorus C.R).rationalMatrix.range = C.L.dual ⊓
      Subgroup.centralizer ((realizedTorus S).rationalMatrix.range : Set _)) :
    ∃ M : MatrixNorm C D d' S, M.x = 1 := by
  let P := pinningDatum d
  let Q := pinningDatum d'
  let A := realizedTorus C.R
  let B := realizedTorus S
  have hA : IsClosedSubgroup A := JordanComponents.isClosedSubgroup_restrict _ C.closed _
    (complexPin P).isMaximalTorus.2.1
  have hB : IsClosedSubgroup B := JordanComponents.isClosedSubgroup_restrict _ hS _
    (complexPin Q).isMaximalTorus.2.1
  have hact (t : DualTorus P) : D.s * A.atPoint t * D.s⁻¹ =
      A.atPoint (dualAction P ((pinnedTwist d θ)⁻¹).val t) := by
    unfold TorusMatrix.atPoint A realizedTorus
    rw [hz, MatrixRepresentation.rationalMatrix_restrict, C.twist,
      MatrixRepresentation.rationalMatrix_restrict]
    exact congrArg C.R.rationalMatrix (dualPointAction_section P (pinnedTwist d θ)⁻¹ t)
  obtain ⟨N⟩ := alignedNorm d d' θ D A B hA hB (hc.le.trans inf_le_left) he hact
  refine ⟨⟨1, 1, ?_, ?_, ?_⟩, rfl⟩
  · rw [hz, map_one, map_one, map_one, inv_one, one_mul, mul_one]
  · rw [innerIso_one_hom, MatrixRepresentation.restrict_id]
    exact hc
  · rw [innerIso_one_hom, MatrixRepresentation.restrict_id]
    exact N

/-- Position the target using the regular cocharacter while leaving the
ambient pinning unchanged. -/
private theorem align (hd : DenseRange ρ) (hz : D.s = C.L.twist)
    (hext : ∀ g w, (g, w) ∈ D.group ↔ (g, w) ∈ C.L.group ∧ C.L.twist * g = g * C.L.twist)
    (hm : ∀ w, (C.σ w, w) ∈ D.group) (hreal : RealizesMatrixAction d' ρ D.matrixLGroup) :
    ∃ S : MatrixRepresentation (DualGroup d') (Fin C.L.n), IsClosedSubgroup S ∧
      S.rationalMatrix.range = D.dual ∧
      (∀ w, ∃ g, (g, w) ∈ D.group ∧
        Implements S g (dualPinnedAction (pinningDatum d') (pinningStar d' (ρ w)))) ∧
      ∃ M : MatrixNorm C D d' S, ∀ σ χ,
        (d.starAction σ).val.weightEquiv (M.aligned.N.f χ) =
          M.aligned.N.f ((d'.starAction σ).val.weightEquiv χ) := by
  let P := pinningDatum d
  let Q := pinningDatum d'
  let p := complexPin P
  let q := complexPin Q
  let A := realizedTorus C.R
  obtain ⟨ν, hreg, hν⟩ := regularFixed p
  let i := A.restrict (CommGroupScheme.groupHom ν)
  let b := fun u : basedAutomorphisms P.datum P.base => p.isoOfBasedRootDatumAut
    (splitOuterEquiv (dualDatum P) ℂ (flipBased P.datum P.base u))
  have htw : C.L.twist ∈ Subgroup.centralizer (Set.range i.rationalMatrix) :=
    pinnedCentralizes p C.R ν hν _ (b (pinnedTwist d θ)⁻¹) C.twist
  have hw (w : W) : C.σ w ∈ Subgroup.centralizer (Set.range i.rationalMatrix) :=
    pinnedCentralizes p C.R ν hν _ (b (pinningStar d (ρ w))) (C.weil w)
  have ha : A.rationalMatrix.range ≤ C.L.dual :=
    (Langlands.Endoscopy.MW.MatrixAlignment.sub C.R p.inclusion).trans_eq C.dual_eq.symm
  have hi : i.rationalMatrix.range ≤ D.dual := by
    intro y hy
    exact (hext y 1).mpr ⟨ha (Langlands.Endoscopy.MW.MatrixAlignment.sub A _ hy),
      (Subgroup.mem_centralizer_iff.mp htw y hy).symm⟩
  obtain ⟨S, x, hS, hs, hx, -, hf, hl⟩ := matrixDominant d' ρ hd D.matrixLGroup hreal i hi
    (fun w => ⟨C.σ w, hm w, hw w⟩)
  change S.rationalMatrix.range = D.dual at hs
  let B := realizedTorus S
  have hib : i.rationalMatrix.range ≤ B.rationalMatrix.range := by
    rw [← hx, dualCocharacter, ← MatrixRepresentation.restrict_comp]
    exact Langlands.Endoscopy.MW.MatrixAlignment.sub B _
  have hb : B.rationalMatrix.range ≤ D.dual := (Langlands.Endoscopy.MW.MatrixAlignment.sub S q.inclusion).trans_eq hs
  have hr := Langlands.Endoscopy.MW.MatrixAlignment.regular p C.R C.closed ν hreg
  have hmax := Langlands.Endoscopy.MW.MatrixAlignment.maximal q S hS
  rw [← C.dual_eq] at hr
  rw [hs] at hmax
  obtain ⟨he, hc⟩ := Langlands.Endoscopy.MW.MatrixAlignment.equalities A.rationalMatrix.range B.rationalMatrix.range
    C.L.dual D.dual i.rationalMatrix.range (Langlands.Endoscopy.MW.MatrixAlignment.abelian A) (Langlands.Endoscopy.MW.MatrixAlignment.abelian B)
    ha hb D.dual_le hib hr hmax
  obtain ⟨M, hM⟩ := normAtOne C D d' hz S hS he hc
  refine ⟨S, hS, hs, hl, M, fun σ => ?_⟩
  obtain ⟨w, h₁, h₂⟩ := Langlands.Endoscopy.MW.MatrixWeyl.approximate hd d d' σ
  rw [h₁, h₂]
  obtain ⟨g, hg, hg'⟩ := hl w
  let a' := pinningStar d' (ρ w)
  have hgi : g ∈ Subgroup.centralizer (Set.range i.rationalMatrix) := by
    rw [← hx]
    apply centralizes S g (dualPinnedAction Q a').asIso (fun y => (hg' y).symm)
    rw [DualDominant.action, show a'.val.weightEquiv x = x from hf (ρ w)]
  apply Langlands.Endoscopy.MW.MatrixWeyl.restrict_action M (C.σ w) (pinningStar d (ρ w)).val a'.val
  · intro t
    rw [hM, MatrixChart.torusAt, innerIso_one_hom, MatrixRepresentation.restrict_id,
      MonoidHom.comp_apply, MonoidHom.comp_apply, C.weil]
    exact congrArg C.R.rationalMatrix (dualPointAction_section P (pinningStar d (ρ w)) t)
  · intro t
    have ht : S.rationalMatrix (dualSection Q t) ∈ B.rationalMatrix.range :=
      ⟨dualTorusSections Q t, S.rationalMatrix_restrict q.inclusion _⟩
    have heq := sameAction D.group A.rationalMatrix.range i.rationalMatrix.range
      (Langlands.Endoscopy.MW.MatrixAlignment.abelian A) (fun m h h' => hr ⟨D.dual_le h, h'⟩) hg (hm w) hgi (hw w)
      _ ((he.le ht).1)
    exact heq.trans ((hg' (dualSection Q t)).symm.trans
      (congrArg S.rationalMatrix (dualPointAction_section Q a' t)))

open private Langlands.Endoscopy.MW.CentralFibre.points_inner from
  Langlands.Endoscopy.MW.CentralTransportProof
open private Langlands.Endoscopy.MW.StarCorrection.character from Langlands.Endoscopy.MW.StarCorrectionProof
open private Langlands.Endoscopy.MW.StarNorm.sections from Langlands.Endoscopy.MW.StarNormProof

omit [CharZero k] in
/-- A correction by one forces every correcting element to be central. -/
private theorem sourceStar (d : GaloisPinningData k (AlgebraicClosure k) G)
    (σ : Gal(AlgebraicClosure k/k)) (hp : IsCorrection d.toSplitPinning σ 1)
    (t : rationalPoints d.toSplitPinning.torus.toGrp) :
    rationalConjugate k (AlgebraicClosure k) G σ (rationalPoints.map d.toSplitPinning.inclusion t) =
      rationalPoints.map d.toSplitPinning.inclusion (starTorusPoint d σ t) := by
  obtain ⟨v, -, hv, ht⟩ := starCorrection d σ
  let f := rationalConjugate k (AlgebraicClosure k) G σ
  have h1 : f.trans (MulAut.conj 1) = f := by
    ext x
    simp only [MulEquiv.trans_apply, MulAut.conj_apply, one_mul, inv_one, mul_one]
  have he : f.trans (rationalPoints.mapEquiv ((baseChanged k (AlgebraicClosure k) G).innerIso v)) =
      f.trans (MulAut.conj v) := by
    apply MulEquiv.ext
    intro y
    rw [MulEquiv.trans_apply, Langlands.Endoscopy.MW.CentralFibre.points_inner]
    rfl
  have hf : SemiPin d.toSplitPinning d.toSplitPinning σ.toRingEquiv f := h1 ▸ hp
  have hc := correction_central hf v (he.symm ▸ hv)
  rw [ht, ← Subgroup.mem_center_iff.mp hc, mul_inv_cancel_right]

section
variable {K : Type} [Field K] [Algebra k K] (e : GaloisPinningData k K H)

open private Langlands.Endoscopy.MW.StarCorrection.square from Langlands.Endoscopy.MW.StarCorrectionProof

private theorem cancelOnTorus {E : Type} [Field E]
    {A B : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom B.X.hom]
    (p : SplitPinning B) (R S : A ≅ B) (V : p.torus ≅ p.torus)
    (h : p.inclusion ≫ (R.symm ≪≫ S).hom = CommGroupScheme.groupHom V.hom ≫ p.inclusion)
    (hi : V.inv = 𝟙 _) (v : rationalPoints B) (hv : S = R ≪≫ B.innerIso v)
    (t : rationalPoints p.torus.toGrp) (x : rationalPoints B)
    (ht : rationalPoints.map p.inclusion t = v * x * v⁻¹) : x = rationalPoints.map p.inclusion t := by
  have hi' : V.hom = 𝟙 _ := by simpa only [hi, Category.comp_id] using V.hom_inv_id
  rw [hv, Iso.trans_hom, Iso.symm_hom, Iso.trans_hom, Iso.inv_hom_id_assoc,
    hi', show CommGroupScheme.groupHom (𝟙 p.torus) = 𝟙 _ from rfl, Category.id_comp] at h
  apply (MulAut.conj v).injective
  rw [MulAut.conj_apply, MulAut.conj_apply, ← ht, ← Langlands.Endoscopy.MW.CentralFibre.points_inner]
  change _ = (t ≫ p.inclusion.hom.hom) ≫ (B.innerIso v).hom.hom.hom
  rw [Category.assoc, ← Grp.comp_hom_hom, h]
  rfl

omit [CharZero k] in
/-- A stable base makes the correcting conjugation trivial on the target torus. -/
private theorem targetStar [IsAlgClosed K] (hs : IsRationalSplitting e) (σ : K ≃ₐ[k] K)
    (t : rationalPoints e.toSplitPinning.torus.toGrp) :
    rationalConjugate k K H σ (rationalPoints.map e.toSplitPinning.inclusion t) =
      rationalPoints.map e.toSplitPinning.inclusion (starTorusPoint e σ t) := by
  obtain ⟨v, hv, -, ht⟩ := starCorrection e σ
  refine cancelOnTorus e.toSplitPinning _ _ _ (Langlands.Endoscopy.MW.StarCorrection.square e σ)
    ?_ v hv _ _ (ht t)
  apply e.toSplitPinning.isSplitTorus.hom_ext_of_characters
  intro χ
  rw [Category.id_comp]
  exact (Langlands.Endoscopy.MW.StarCorrection.character e σ 1 (by
    rw [Subgroup.coe_one, one_mul, e.starAction_eq_galoisAction σ (hs.1 σ)]) χ).symm
end

private theorem strict (hp : ∀ σ, IsCorrection d.toSplitPinning σ 1) (hs : IsRationalSplitting d')
    (L : LatticeNorm d.toSplitPinning d'.toSplitPinning ((baseChange (baseMap k (AlgebraicClosure k))).mapIso θ))
    (h : ∀ σ χ, (d.starAction σ).val.weightEquiv (L.f χ) = L.f ((d'.starAction σ).val.weightEquiv χ)) :
    ∀ σ t, ∃ s,
      rationalConjugate k (AlgebraicClosure k) G σ (L.chart.sourceT t) = L.chart.sourceT s ∧
      rationalConjugate k (AlgebraicClosure k) H σ (L.chart.targetT (L.chart.ξPoints t)) =
        L.chart.targetT (L.chart.ξPoints s) := by
  intro σ t
  refine ⟨starTorusPoint d σ t, sourceStar d σ (hp σ) t, ?_⟩
  have hf := (((latticeNorm (G := baseChanged k (AlgebraicClosure k) G)
    (H := baseChanged k (AlgebraicClosure k) H)
    (α := (baseChange (baseMap k (AlgebraicClosure k))).mapIso θ)).1 L).1 L.chart.ξ).mp rfl
  rw [← hf] at h
  have he := Langlands.Endoscopy.MW.StarNorm.sections d.toSplitPinning d'.toSplitPinning σ.toRingEquiv (d.starAction σ)
    (d'.starAction σ) (Iso.refl _) L.chart.ξ (fun χ => by
      rw [Iso.refl_inv, Category.id_comp]
      exact h σ χ) t
  have hid : ∀ y, rationalPoints.map (CommGroupScheme.groupHom (Iso.refl d.toSplitPinning.torus).hom)
      y = y := fun y => Category.comp_id y
  rw [hid] at he
  exact (targetStar d' hs σ (L.chart.ξPoints t)).trans (congrArg L.chart.targetT he.symm)

end ParticularTarget

open ParticularTarget in
/-- For the full pinned fixed extension the torus norm descends at the identity conjugators. -/
theorem particularTarget : ParticularTargetStatement := by
  intro k _ _ W _ _ _ A ρ L a D B hB hd hz hext
  have : IsAffineHom A.group.X.hom := A.reductive.isAffineHom
  have : Smooth A.group.X.hom := A.reductive.smooth
  have hactual := B.actual
  have hpair : B.datum.s = B.C.L.twist ∧
      ∀ g w, (g, w) ∈ B.datum.group ↔ (g, w) ∈ B.C.L.group ∧
        B.C.L.twist * g = g * B.C.L.twist := by
    let fixed := fun x : Σ J : TwistedMatrixLGroup W, Σ b : W → ComplexGL J.n, EndoscopicDatum J b =>
      x.2.2.s = x.1.twist ∧ ∀ g w, (g, w) ∈ x.2.2.group ↔ (g, w) ∈ x.1.group ∧
        x.1.twist * g = g * x.1.twist
    exact (congrArg fixed hactual).mpr ⟨hz, hext⟩
  have hm (w : W) : (B.C.σ w, w) ∈ B.datum.group := by
    refine (hpair.2 _ _).mpr ⟨(B.C.mem _ _).mpr ?_, (B.C.commute w).eq⟩
    rw [mul_inv_cancel]
    exact Subgroup.one_mem _
  obtain ⟨H, hH, hft, hqs, d', hs, hr⟩ := realize B.C B.datum hd hB.2 hm
  obtain ⟨S, hS, him, hl, M, h⟩ := align B.C B.datum d' hd hpair.1 hpair.2 hm hr
  exact ⟨⟨H, hqs, d', S, hS, him, hl, M⟩,
    strict d' hB.1.1 hs M.aligned.N h⟩

end Langlands.Stabilization.Descent
