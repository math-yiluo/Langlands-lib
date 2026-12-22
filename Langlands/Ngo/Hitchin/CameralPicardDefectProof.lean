import Langlands.Ngo.Hitchin.CameralPicardDefect
import Langlands.Ngo.Hitchin.CameralDiscriminantSumProof
import Langlands.Ngo.Local.CameralPicardProof
import Langlands.GroupScheme.ProductProperties
import Langlands.GroupScheme.Lie.FiniteDimensional

/-! # The stack kernel dimension via compatible local Picard quotients -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
universe u v w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open CommRingCat (ofHom)
open scoped Langlands.Ngo.Local

namespace Langlands.Ngo.Hitchin
open DeltaCodimension
attribute [local instance] finite_weylGroup

open Langlands.GroupScheme.Loop Langlands.GroupScheme.IntegralModel
open Langlands.GroupScheme.FppfTorsor

namespace PicardDisc

local instance : MorphismProperty.ContainsIdentities (@Smooth : MorphismProperty Scheme.{u}) :=
  ⟨fun _ => inferInstance⟩

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω]

open scoped CategoryTheory.MonObj CategoryTheory.Obj in
/-- The finite product can have factors of different dimensions. -/
lemma product_dimension {I : Type u} [Fintype I] (Q : I → GroupScheme (Spec (.of Ω)))
    (ha : ∀ i, IsAffineHom (Q i).X.hom) (hs : ∀ i, Smooth (Q i).X.hom)
    (n : I → ℕ) (hn : ∀ i, topologicalKrullDim (Q i).X.left = (n i : WithBot ℕ∞)) :
    topologicalKrullDim (GroupScheme.pi Q).X.left = ((∑ i, n i : ℕ) : WithBot ℕ∞) := by
  classical
  have : IsAffineHom (GroupScheme.pi Q).X.hom := prop_pi_hom @IsAffineHom Q ha
  have : Smooth (GroupScheme.pi Q).X.hom := prop_pi_hom @Smooth Q hs
  let L := LinearMap.pi fun i => Lie.targetMapLinear (Pi.π Q i) Ω
  have hL : Function.Bijective L := by
    constructor
    · intro x y e
      apply Additive.toMul.injective
      apply Subtype.ext
      apply (piPointsEquiv Q _).injective
      funext i
      exact congrArg (fun z => z.toMul.val) (congrFun e i)
    · intro x
      obtain ⟨w, hw⟩ := (piPointsEquiv Q _).surjective (fun i => (x i).toMul.val)
      have hw' : w ∈ lieKernel (GroupScheme.pi Q) Ω := by
        change Lie.reduction (GroupScheme.pi Q) w = 1
        apply (piPointsEquiv Q _).injective
        rw [map_one]
        funext i
        change Lie.reduction (Q i) (piPointsEquiv Q _ w i) = 1
        rw [hw]
        exact (x i).toMul.property
      refine ⟨Additive.ofMul ⟨w, hw'⟩, ?_⟩
      funext i
      apply Additive.toMul.injective
      apply Subtype.ext
      exact congrFun hw i
  rw [Lie.topologicalKrullDim_eq_finrank_kernel, (LinearEquiv.ofBijective L hL).finrank_eq,
    Module.finrank_pi_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi := hn i
  rw [Lie.topologicalKrullDim_eq_finrank_kernel] at hi
  exact_mod_cast hi

lemma kernel_exists {G H : CommGroupScheme (Spec (.of (PowerSeries Ω)))}
    [IsAffineHom G.toGrp.X.hom] [IsAffineHom H.toGrp.X.hom]
    [Smooth G.toGrp.X.hom] [Smooth H.toGrp.X.hom] (f : G ⟶ H)
    (hf : IsIso ((GroupScheme.baseChange (Spec.algebraMap (PowerSeries Ω) (LaurentSeries Ω))).map
      (CommGroupScheme.groupHom f))) :
    ∃ Q, IsPicardDiscKernel f Q ∧
      topologicalKrullDim Q.X.left = (↑(lieColength (CommGroupScheme.groupHom f)) : WithBot ℕ∞) := by
  obtain ⟨Q, hc, ha, hs, ⟨P⟩, hdim⟩ := Jets.exists_positiveQuotient (CommGroupScheme.groupHom f) hf
  refine ⟨Q, ⟨inferInstance, inferInstance, inferInstance, inferInstance, hc, ha, hs, ?_⟩, hdim⟩
  exact P.kernelPresentation hf _ _ (isLoopMap_mapGroupOfTwists _)
    (grassmannianInjective (k := CommRingCat.of Ω) G.toGrp)
    (grassmannianInjective (k := CommRingCat.of Ω) H.toGrp)
    (localRepresentative (k := CommRingCat.of Ω) G.toGrp)
    (loopClassDescent (K := Ω) G.toGrp)

lemma local_dimension {ι : Type v} [Finite ι] {M : Type u} {N : Type z}
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ M] [Module.Finite ℤ M]
    [Module.Free ℤ N] [Module.Finite ℤ N] {P : RootDatum ι M N} [P.IsReduced]
    (β : P.Base) (hΩ : GoodCharacteristic Ω β)
    (α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω) (hα : α (rootDiscriminant Ω P) ≠ 0)
    [Module.Finite (PowerSeries Ω) (Local.cameralAlgebra α)]
    {G H : CommGroupScheme (Spec (.of (PowerSeries Ω)))} (f : G ⟶ H) (hf : IsCameralDiscMap α f) :
    ∃ Q, IsPicardDiscKernel f Q ∧
      topologicalKrullDim Q.X.left = (Local.lieDefectDimension α : WithBot ℕ∞) := by
  obtain ⟨hG, hH, hGS, hHS, _, g, d, hg, hT, he⟩ := hf
  have : IsAffineHom G.toGrp.X.hom := isAffineHom_of_isAffine _
  have : IsAffineHom H.toGrp.X.hom := isAffineHom_of_isAffine _
  obtain ⟨_, hP, -, -, -, hdim, -⟩ := Local.cameralPicard Ω ι M N P β hΩ α hα G g hg hT
  obtain ⟨hb, -⟩ := hP
  obtain ⟨Q, hQ, hq⟩ := kernel_exists f (by
    rw [he]
    exact AffinePointComparison.isIso_baseChange_map (LaurentSeries Ω) _
      (isIso_normalizedComparison (LaurentSeries Ω) _ _ g d hb hg))
  refine ⟨Q, hQ, ?_⟩
  rw [hq, he, (hdim H d).2.1]
  simp

lemma product_result {k : Type u} [Field k] {X : Over (Spec (.of k))}
    {t : Spec (.of Ω) ⟶ Spec (.of k)} {J H : CommGroupScheme (family X (Over.mk t)).left}
    (j : J ⟶ H) (V : (family X (Over.mk t)).left.Opens)
    (ha : IsAffineHom J.toGrp.X.hom) (hb : IsAffineHom H.toGrp.X.hom)
    (hs : Smooth J.toGrp.X.hom) (ht : Smooth H.toGrp.X.hom)
    (hi : IsIso ((CommGroupScheme.baseChange V.ι).map j)) (hp : HasPicardDiscProduct X t j)
    (S : Finset (Over.mk t ⟶ X)) (hS : ∀ x, x ∈ S ↔ mark X x (IsLocalRing.closedPoint Ω) ∉ V)
    (n : (Over.mk t ⟶ X) → ℕ)
    (h : ∀ x : S, ∃ (Q : GroupScheme (Spec (.of Ω))) (d : FormalDisc X t),
      d.point = x.val.left ∧ IsPicardDiscKernel ((CommGroupScheme.baseChange d.map).map j) Q ∧
      topologicalKrullDim Q.X.left = (n x : WithBot ℕ∞)) :
    let Y := Over.mk (projection X (Over.mk t))
    HasGlobalDefect Y j (∑ x ∈ S, n x) ∧ ∃ R : PicardKernelRepresentation Y j, Smooth R.group.X.hom := by
  intro Y
  choose Q d hd hQ hdim using h
  have hA (x : S) : IsAffineHom (Q x).X.hom := by
    obtain ⟨_, _, _, _, _, hax, -⟩ := hQ x
    exact hax
  have hT (x : S) : Smooth (Q x).X.hom := by
    obtain ⟨_, _, _, _, _, _, hsx, -⟩ := hQ x
    exact hsx
  obtain ⟨R, ⟨e⟩⟩ := hp ha hb hs ht V hi S hS Q (fun x => ⟨d x, hd x, hQ x⟩)
  let e' := (Grp.forget _).mapIso e
  refine ⟨⟨R, ?_⟩, R, ?_⟩
  · have he := ((Over.forget _).mapIso e').hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _
    refine he.trans ?_
    rw [← Finset.sum_coe_sort]
    exact product_dimension Q hA hT (fun x => n x) hdim
  · exact (MorphismProperty.overObj (@Smooth : MorphismProperty Scheme.{u})).prop_of_iso e'.symm
      (prop_pi_hom @Smooth Q hT)

end PicardDisc

/-- The product of the smooth local kernels also gives a smooth representation
of the stack kernel for use in comparing it with the unframed kernel. -/
theorem cameralPicardDefectAndSmooth :
  ∀ (k : Type u) [Field k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [QuasiCompact X.hom] [GeometricallyConnected X.hom]
    {ι : Type v} [Finite ι] {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    {P : RootDatum ι M N} [P.IsReduced] (β : P.Base), GoodCharacteristic k β →
  ∀ {Θ : Type w} [Group Θ] [Finite Θ] {ρ : EtaleRightTorsor X.left Θ} {act : Θ →* P.Aut}
    (B : ToralTwist X.hom ρ act) {δ : ToralDilation k P} (E : B.Dilation δ)
    (H : B.Weyl) (R : Over X.left) [IsFinite R.hom] [Etale R.hom]
    (s : ρ.F.obj (op R)) (F : DeckSections R H.group (weylAction act)),
    (∀ Z : Over X.left, Function.Bijective fun f : Z ⟶ R => ρ.F.map f.op s) →
    (∀ θ : Θ, ρ.F.map (F.deck θ).asIso.hom.op s =
      ρ.act s (LocallyConstant.const R.left θ⁻¹)) →
    (∀ w : P.weylGroup, F.coord w = H.chart s (ConstantFinite.point R w)) →
  ∀ (D : LineBundle X.left) (A : Over (Spec (.of k))) (a : Parameter X (E.twistedBase D) A)
    (σ : SchemeAction H.group (E.twistedSpace D)) (hπ : σ.IsInvariant (E.twistedCover D)),
    (∀ (Z : Over X.left) (r : LineFrame D Z) (w : Z ⟶ H.group.X) (x : Z ⟶ E.twistedSpace D),
      let τ := scalarTwist (Dilation.ofGm E.spaceAction) D
      τ.chart r (σ.act w x) = H.action.act w (τ.chart r x)) →
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    let rs := E.twistedRegular D
    let U := regularBase X rs a
    let Δ := cameralDelta X rs a σ (E.twistedCover D) hπ R F (deckCharacterAction act)
    ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ U.left),
      let p := FramedFibre.special rs a b
      let t := b ≫ U.hom
      let Y := Over.mk (projection X (Over.mk t))
      ∀ {J H' : CommGroupScheme Y.left} (j : J ⟶ H'),
        CameralPicardDiscs E p j → HasPicardDiscProduct X t j →
          HasGlobalDefect Y j (Δ Ω b) ∧ ∃ R : PicardKernelRepresentation Y j, Smooth R.group.X.hom := by
  classical
  intro k _ X _ _ _ ι _ M N _ _ _ _ _ _ P _ β hk Θ _ _ ρ act B δ E H R _ _ s F hs ht hf
    D A a σ hπ hσ
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro rs U Δ Ω _ _ b p t Y J H' j hd hp
  let := (Spec.preimage t).hom.toAlgebra
  have hΩ : GoodCharacteristic Ω β := by
    unfold GoodCharacteristic at hk ⊢
    rwa [← Algebra.ringChar_eq k Ω]
  obtain ⟨hex, S, hS, hsum⟩ := cameralDiscriminantSum k X β hk B E H R s F hs ht hf D A a σ hπ hσ Ω b
  obtain ⟨hJ, hH, hJs, hHs, hi, hbad⟩ := hd
  have hchoice (x : Over.mk t ⟶ X) : ∃ α, IsSectionArc E p x α ∧
      (x ∈ S → ∃ d : FormalDisc X t, d.point = x.left ∧
        IsCameralDiscMap α ((CommGroupScheme.baseChange d.map).map j)) := by
    by_cases hx : x ∈ S
    · obtain ⟨α, d, he, hj, hframe⟩ := hbad x ((hS x).mp hx)
      exact ⟨α, ⟨d, he, hframe⟩, fun _ => ⟨d, he, hj⟩⟩
    · obtain ⟨α, hα⟩ := hex x
      exact ⟨α, hα, fun h => (hx h).elim⟩
  choose α hα hdisc using hchoice
  obtain ⟨hn, -, hfin, _, -, he, -⟩ := hsum α hα
  change Δ Ω b = ∑ x ∈ S, Local.lieDefectDimension (α x) at he
  rw [he]
  refine PicardDisc.product_result j (regularOpen X rs p) hJ hH hJs hHs hi hp S hS
    (fun x => Local.lieDefectDimension (α x)) ?_
  intro x
  obtain ⟨d, hd, hf⟩ := hdisc x x.property
  obtain ⟨Q, hQ, hdim⟩ := PicardDisc.local_dimension β hΩ (α x) (hn x) _ hf
  exact ⟨Q, d, hd, hQ, hdim⟩

theorem cameralPicardDefect : CameralPicardDefectStatement.{u,v,w,z} := by
  intro k _ X _ _ _ ι _ M N _ _ _ _ _ _ P _ β hk Θ _ _ ρ act B δ E H R _ _ s F hs ht hf
    D A a σ hπ hσ
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro rs U Δ Ω _ _ b p t Y J H' j hd hp
  exact (cameralPicardDefectAndSmooth k X β hk B E H R s F hs ht hf D A a σ hπ hσ Ω b j hd hp).1

end Langlands.Ngo.Hitchin
