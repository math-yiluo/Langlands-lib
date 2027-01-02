import Langlands.Stabilization.Descent.ParticularComparison
import Langlands.Stabilization.Descent.ParticularOriginProof
import Langlands.Stabilization.Descent.ParticularBlocksProof
import Langlands.Stabilization.Descent.ParticularModelsProof
import Langlands.Stabilization.Descent.ParticularDualProof
import Langlands.Stabilization.Descent.ParticularFixedProof
import Langlands.Endoscopy.Principal.PinnedFixedCentralizerProof
import Langlands.Endoscopy.MW.DualTwistProof
import Langlands.GroupScheme.Rational.CentralPointRoots
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof
import Langlands.GroupScheme.SimplyConnected.SplitNecessity

/-! # The pinned dual comparison in the chosen block coordinates -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 3200
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.ParticularDual

open GroupScheme Endoscopy Endoscopy.MW Endoscopy.LocalDuality Endoscopy.Parameter
open Elliptic Ngo GeometricCoefficients

attribute [local instance] affine finiteType Endoscopy.MW.geometricAffine

namespace Comparison

private theorem dual_center (D : Nonstandard.BasedDatum.{0,0,0})
    (hspan : D.datum.corootSpan ℤ = ⊤) :
    Subgroup.center (rationalPoints (complexDual D)) = ⊥ := by
  have hG := (splitPinning (dualDatum D) ℂ).isConnectedReductive
  have : Smooth (complexDual D).X.hom := hG.smooth
  have : IsAffineHom (complexDual D).X.hom := hG.isAffineHom
  apply eq_bot_iff.mpr
  intro z hz
  have hc := mem_center_of_commute_rationalPoints (G := complexDual D) z
    (fun y => (Subgroup.mem_center_iff.mp hz y).symm)
  have hm : z ∈ (dualCentre D).map (dualSection D) := by
    rw [dualCentre_map]
    exact hc
  obtain ⟨κ, hκ, rfl⟩ := hm
  let f : D.Y →ₗ[ℤ] Additive ℂˣ := κ.toAdditiveRight.toIntLinearMap
  have hf : D.datum.corootSpan ℤ ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact congrArg Additive.ofMul (hκ i)
  have hk : κ = 1 := by
    apply MonoidHom.ext
    intro y
    have hy : y.toAdd ∈ D.datum.corootSpan ℤ := by rw [hspan]; trivial
    exact congrArg Additive.toMul (LinearMap.mem_ker.mp (hf hy))
  rw [hk, map_one]
  exact Subgroup.one_mem _

/-- The full fixed locus has connected matrix image. Centralizing it implies
centralizing the image of the neutral component of the same equalizer. -/
private theorem pinned_image (G : GroupScheme (Spec (CommRingCat.of ℂ)))
    [IsAffineHom G.X.hom] (p : SplitPinning G) (α : Aut G) (u : p.Iso p) (hu : u.groupIso = α.asIso)
    (hZ : Subgroup.center (rationalPoints G) = ⊥) (hα : IsOfFinOrder α)
    (n : ℕ) (R : MatrixRepresentation G (Fin n)) :
    IsConnected (R.rationalMatrix '' {x | onSections G α x = x}) ∧
    ∀ x : rationalPoints G, (∀ y : rationalPoints G, onSections G α y = y → x * y = y * x) → x = 1 := by
  have he : α = Aut.of u.groupIso := by rw [hu]
  subst α
  obtain ⟨C, i, hi, hc⟩ := endomorphismFixedSubgroup_isClosedRepresentable u.groupIso.hom
  have hr : {x : rationalPoints G | onSections G (Aut.of u.groupIso) x = x} =
      Set.range (rationalPoints.map i) := by
    ext x
    change x ∈ (endomorphismFixedSubgroup u.groupIso.hom).carrier (Over.mk (𝟙 _)) ↔ _
    rw [← hi.2]
    exact SubgroupFunctor.mem_range
  constructor
  · rw [hr, ← Set.range_comp]
    exact (adjointFixed G p u hZ hα C i hi hc).2 n R
  intro x hx
  have : IsClosedImmersion i.hom.hom.left := hc
  have : IsAffineHom C.X.hom := by
    rw [← i.hom.hom.w]
    infer_instance
  obtain ⟨m, hm, hpow⟩ := hα.exists_pow_eq_one
  obtain ⟨hs, -⟩ := finiteOrderFixedReductive ℂ G p.isConnectedReductive (Aut.of u.groupIso)
    m (Nat.cast_ne_zero.mpr hm.ne') hpow C i hi hc
  apply Subgroup.mem_bot.mp
  rw [← hZ, ← Principal.pinnedFixedCentralizer G p u C i hi]
  apply Subgroup.mem_centralizer_iff.mpr
  rintro y ⟨c, rfl⟩
  apply Eq.symm
  apply hx
  apply (Set.ext_iff.mp hr _).mpr
  refine ⟨rationalPoints.map (identityComponentι C) c, ?_⟩
  rw [rationalPoints.map_apply, rationalPoints.map_apply, rationalPoints.map_apply,
    Grp.comp_hom_hom, Category.assoc]

variable {F : Type} [Field F] [NumberField F] (X : GeometricCoefficients.Triplet F) (d : Pin X)

private theorem center_of_sc (hsc : IsSimplyConnected X.group.G) :
    Subgroup.center (rationalPoints (DualGroup d)) = ⊥ := by
  apply dual_center (pinningDatum d)
  have hs := isSimplyConnectedFieldExtension F (AlgebraicClosure F) X.group.G hsc
  exact splitSimplyConnectedCorootSpan (AlgebraicClosure F) _ hs _ d.isSplitTorus _
    d.isMaximalTorus _ _ d.isRootDatum d.isReduced

/-- Change the dependent matrix size along the equality of twisted L-groups,
keeping the chart representation and its homomorphic section together. -/
private theorem transport (A : Chart X d) (L : Data.TwistedMatrixLGroup X.base.W)
    (e : A.C.L = L) :
    ∃ (R : MatrixRepresentation (DualGroup d) (Fin L.n)) (σ : X.base.W →* ComplexGL L.n),
      HEq A.C.R R ∧ HEq A.C.σ σ ∧ IsClosedSubgroup R ∧ Function.Injective R.rationalMatrix ∧
      R.rationalMatrix.range = L.dual ∧ Continuous σ ∧ (∀ w, (σ w, w) ∈ L.group) ∧
      (∀ w x, σ w * R.rationalMatrix x * (σ w)⁻¹ =
        R.rationalMatrix (dualWeilAction d X.base.projection.toMonoidHom w x)) ∧
      (∀ x, L.twist * R.rationalMatrix x * L.twist⁻¹ =
        R.rationalMatrix (dualPointTwist d X.twist x)) ∧
      (∀ w, Commute L.twist (σ w)) ∧ (∃ n : ℕ, 0 < n ∧ L.twist ^ n = 1) ∧
      HEq (A.C.twistedEntry 1) L.twist ∧
      HEq (A.C.matrixCocycle 1) (1 : X.base.W → ComplexGL L.n) := by
  subst L
  refine ⟨A.C.R, A.C.σ, HEq.rfl, HEq.rfl, A.C.closed, A.C.faithful, ?_, A.C.continuous,
    ?_, A.C.weil, A.C.twist, A.C.commute, A.C.finite, ?_, ?_⟩
  · apply Subgroup.ext
    intro g
    change g ∈ A.C.R.rationalMatrix.range ↔ (g, (1 : X.base.W)) ∈ A.C.L.group
    rw [A.C.mem, map_one, inv_one, mul_one]
  · intro w
    rw [A.C.mem, mul_inv_cancel]
    exact Subgroup.one_mem _
  · apply heq_of_eq
    rw [MatrixChart.twistedEntry, map_one, one_mul]
  · apply heq_of_eq
    funext w
    change A.C.R.rationalMatrix (centralPoint d 1) = 1
    rw [map_one, map_one]

/-- The embedding in the selected component model is computed by the very
same representation after transport of the Galois L-group. -/
private theorem model_at (B : Blocks d X.twist)
    (L : Endoscopy.Generic.MatrixLGroup (Field.absoluteGaloisGroup F)) (e : L = B.coordinates.L)
    (R : MatrixRepresentation (DualGroup d) (Fin L.n))
    (hR : HEq R (DualModelConstruction.bigRep (pinningDatum d) B.φ)) :
    ∃ (h : IsMaximalTorus d.inclusion) (M : DualModel F X.group.G L),
      M.embed (choice X.group d h) = R.rationalMatrix.comp (dualSection (pinningDatum d)) ∧
      ∀ ν, IsDualRoot (choice X.group d h) L (M.embed (choice X.group d h)) ν ↔
        ν ∈ Set.range d.rootDatum.coroot := by
  subst L
  have er : R = DualModelConstruction.bigRep (pinningDatum d) B.φ := eq_of_heq hR
  subst R
  exact (models X.base.G X.component X.base.twist d X.twist B).2.2

/-- Faithfulness reflects both the fixed-point equation and the condition
of commuting with all fixed points. -/
private theorem fixed_properties (R : MatrixRepresentation (DualGroup d) (Fin X.base.L.n))
    (hinj : Function.Injective R.rationalMatrix) (hr : R.rationalMatrix.range = X.base.L.dual)
    (ht : ∀ x, X.dualTwist * R.rationalMatrix x * X.dualTwist⁻¹ =
      R.rationalMatrix (dualPointTwist d X.twist x))
    (hsc : IsSimplyConnected X.group.G) (hf : IsOfFinOrder (dualSchemeTwist d X.twist))
    (u : (splitPinning (dualDatum (pinningDatum d)) ℂ).Iso
      (splitPinning (dualDatum (pinningDatum d)) ℂ))
    (hu : u.groupIso = (dualSchemeTwist d X.twist).asIso) :
    fixed X = R.rationalMatrix '' {x | dualPointTwist d X.twist x = x} ∧
    IsConnected (fixed X) ∧ ∀ M : Maximal X, M.Rigid := by
  have eq : fixed X = R.rationalMatrix '' {x | dualPointTwist d X.twist x = x} := by
    ext g
    constructor
    · rintro ⟨hg, hc⟩
      rw [← hr] at hg
      obtain ⟨x, rfl⟩ := hg
      refine ⟨x, hinj ?_, rfl⟩
      rw [← ht, hc, mul_inv_cancel_right]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, mul_inv_eq_iff_eq_mul.mp ?_⟩
      · rw [← hr]
        exact ⟨x, rfl⟩
      rw [ht, show dualPointTwist d X.twist x = x from hx]
  have : IsAffineHom (DualGroup d).X.hom :=
    (splitPinning (dualDatum (pinningDatum d)) ℂ).isConnectedReductive.isAffineHom
  obtain ⟨hconn, hcentral⟩ := pinned_image (DualGroup d) _ _ u hu (center_of_sc X d hsc) hf _ R
  refine ⟨eq, eq.symm ▸ hconn, ?_⟩
  intro M g hg hc
  rw [← hr] at hg
  obtain ⟨x, rfl⟩ := hg
  have hx : x = 1 := by
    apply hcentral
    intro y hy
    have hy' : R.rationalMatrix y ∈ fixed X := eq.symm ▸ Set.mem_image_of_mem _ hy
    apply hinj
    rw [map_mul, map_mul]
    exact hc _ ((M.dual _).mpr hy')
  rw [hx, map_one]

private theorem center_of_rigid (M : Maximal X) (h : M.Rigid) :
    Endoscopy.Data.center X.base.L = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply h g hg.1
  intro y hy
  exact (Subgroup.mem_centralizer_iff.mp hg.2 y ((M.dual y).mp hy).1).symm

end Comparison

open Comparison

/-- The pinned dual comparison and maximal datum use the prescribed triplet
and its chosen block coordinates. -/
theorem comparison : ComparisonStatement := by
  intro F _ _ X d a b hsc hsplit hb ha huses
  have h := origin d X.twist a b hsplit X.outerOrder hb
  refine ⟨h, ?_⟩
  obtain ⟨_, _, _, _, _, _, hf, ⟨u, hu, _⟩, _⟩ := h
  obtain ⟨B, hB⟩ := huses
  obtain ⟨A, hrep, _⟩ := blocks.2 X d B hB
  obtain ⟨R, σ, er, es, hclosed, hinj, hr, hc, hmem, hw, ht, hcomm, hn, he, hz⟩ :=
    transport X d A X.L A.same
  obtain ⟨hm, model, hembed, hroots⟩ := model_at X d B X.base.galoisL
    (congrArg Coordinates.L hB) R (er.symm.trans hrep)
  obtain ⟨heq, hconn, hrigid⟩ := fixed_properties X d R hinj hr ht hsc hf u hu
  obtain ⟨M, hsec⟩ := maximal X ha hn σ hc hmem hcomm hconn
  exact ⟨{
    A := A
    R := R
    rep_eq := er
    closed := hclosed
    faithful := hinj
    range_eq := hr
    maximal := hm
    model := model
    embed_eq := hembed
    roots := hroots
    σ := σ
    section_eq := es
    continuous := hc
    weil := hw
    twist := ht
    commute := hcomm
    finite := hn
    extension := DualTwist.extension d X.twist X.base.projection.toMonoidHom
    extends_twist := DualTwist.extendsTwist d X.twist X.base.projection.toMonoidHom
    M := M
    entry_eq := he.trans (heq_of_eq M.s_eq.symm)
    prescribed := hz.trans (heq_of_eq ha.symm)
    actual := hz.trans (heq_of_eq M.cocycle_eq.symm)
    section_mem := hsec
    fixed_eq := heq
    connected := hconn
    center_eq := center_of_rigid X M (hrigid M)
    rigid := hrigid M }⟩

end Langlands.Stabilization.Descent.ParticularDual
