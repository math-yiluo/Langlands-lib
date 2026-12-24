import Langlands.Endoscopy.Weighted.DiagramOriginalDirection
import Langlands.GroupScheme.Rational.WeylPositiveCocharacter
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Rational.CentralCocharacterDescent
import Langlands.GroupScheme.Rational.CentralTorusFixedness
import Langlands.GroupScheme.Reductive.AdjointOuterFiniteOrder
import Langlands.GroupScheme.Reductive.AlgebraicExtensionAscent
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.MaximalSplitComparison
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting

/-! # Central cocharacters under the matching diagram quotient -/

noncomputable section
universe u v w z
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace DiagramIntegralPair

section Criterion

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- Over an algebraically closed field, invariance under normalizer points
forces centrality on all test schemes. -/
theorem central_of_normalizer (hG : IsConnectedReductive G)
    (t : T.toGrp ⟶ G) (ht : IsMaximalTorus t) (ν : cocharacterLattice T)
    (h : ∀ n : normalizerPoints t, ∀ z : rationalPoints (Gm (Spec (CommRingCat.of k))).toGrp,
      MulAut.conj n.val (rationalPoints.map (CommGroupScheme.groupHom ν ≫ t) z) =
        rationalPoints.map (CommGroupScheme.groupHom ν ≫ t) z) :
    IsCentral (CommGroupScheme.groupHom ν ≫ t) := by
  let := hG.isAffineHom
  let := hG.smooth
  let := hG.connectedSpace
  have hT := toriAreSplit_of_isSepClosed k _ ht.1
  have hm := ht.isMaximalSplitTorus hT
  let := hm.isSplitSubtorus.mono
  have hroot := relativeRootSystem k G hG T t hm
  have hfix : ∀ w : relativeWeylGroup t, relativeWeylCocharacterAction t w ν = ν := by
    intro w
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    have hn := isNormalizingPoint_normalizingAut t n
    have heq : CommGroupScheme.groupHom (ν ≫ (normalizingAut t n).hom) ≫ t =
        CommGroupScheme.groupHom ν ≫ t := by
      change (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom
        (normalizingAut t n).hom) ≫ t = _
      rw [Category.assoc, ← hn, ← Category.assoc]
      let : Smooth (Gm (Spec (CommRingCat.of k))).toGrp.X.hom := isSplitTorus_gm.smooth
      let : IsReduced (Gm (Spec (CommRingCat.of k))).toGrp.X.left :=
        Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _
          (Gm (Spec (CommRingCat.of k))).toGrp.X.hom
      apply Grp.hom_ext
      apply hom_ext_rationalPoints
      intro z
      rw [Grp.comp_hom_hom, ← Category.assoc]
      exact (rationalPoints_map_innerIso_hom G n.val
        (rationalPoints.map (CommGroupScheme.groupHom ν ≫ t) z)).trans (h n z)
    have hj : (SubgroupFunctor.range t).IsRepresentedBy t := ⟨ht.2.1.mono_overHom, rfl⟩
    exact congrArg Additive.ofMul (hj.hom_ext heq)
  apply rootAnnihilatorCentrality k G T hT t ν
  intro α hα
  obtain ⟨w, hw⟩ := hroot.exists_isRelativeReflection hα
  have hp := latticePairing_relativeWeyl t w α ν
  rw [hw.relativeWeylCharacterAction_apply_self t hT, hfix w, map_neg, LinearMap.neg_apply] at hp
  omega

end Criterion

variable {F : Type u} [Field F]

local notation "Ω" => SeparableClosure F
local notation "β" => baseMap F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (baseMap F (SeparableClosure F))
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- In geometric point coordinates, an element of the scheme normalizer
preserves the range of the torus. -/
theorem normalizer_range {H : GroupScheme (Spec (CommRingCat.of F))}
    {U : CommGroupScheme (Spec (CommRingCat.of F))} (j : U.toGrp ⟶ H)
    (n : normalizerPoints (T := (CommGroupScheme.baseChange β).obj U) ((𝔹).map j)) :
    (affinePointsTarget U.toGrp j 𝔸).range.map
      (MulAut.conj (baseChangeCoeffEquiv F Ω H n.val)).toMonoidHom =
        (affinePointsTarget U.toGrp j 𝔸).range := by
  let t : ((CommGroupScheme.baseChange β).obj U).toGrp ⟶ baseChanged F Ω H := (𝔹).map j
  let e := baseChangeCoeffEquiv F Ω H
  let J := (affinePointsTarget U.toGrp j 𝔸).range
  have h (m : normalizerPoints t) (y : H.affinePoints 𝔸) (hy : y ∈ J) :
      MulAut.conj (e m.val) y ∈ J := by
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨z, rfl⟩ := (baseChangeCoeffEquiv F Ω U.toGrp).surjective x
    have hm := isNormalizingPoint_normalizingAut t m
    refine ⟨baseChangeCoeffEquiv F Ω U.toGrp
      (rationalPoints.map (CommGroupScheme.groupHom (normalizingAut t m).hom) z), ?_⟩
    rw [← baseChangeCoeffEquiv_map, ← baseChangeCoeffEquiv_map]
    let z' : rationalPoints ((CommGroupScheme.baseChange β).obj U).toGrp := z
    have eq := congrArg (fun f => rationalPoints.map f z') hm.symm
    rw [rationalPoints.map_comp_apply, rationalPoints.map_comp_apply,
      rationalPoints_map_innerIso_hom] at eq
    exact (congrArg e eq).trans (by rw [map_mul, map_mul, map_inv]; rfl)
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact h n y hy
  · intro y hy
    refine ⟨_, h n⁻¹ y hy, ?_⟩
    change MulAut.conj (e n.val) (MulAut.conj (e n.val⁻¹) y) = y
    rw [MulAut.conj_apply, MulAut.conj_apply, map_inv, inv_inv]
    group

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

/-- Each target Weyl action lifts to conjugation in the source. Thus the
quotient carries a central torus point to a normalizer-fixed point. -/
theorem quotient_fixed (D : DiagramReference F)
    (x : rationalPoints (baseChanged F Ω D.T.toGrp))
    (hx : rationalPoints.map ((𝔹).map D.t) x ∈ Subgroup.center (rationalPoints (baseChanged F Ω D.G)))
    (n : normalizerPoints (T := (CommGroupScheme.baseChange β).obj D.U) ((𝔹).map D.u)) :
    MulAut.conj n.val (rationalPoints.map ((𝔹).map D.u) (rationalPoints.map D.ξ x)) =
      rationalPoints.map ((𝔹).map D.u) (rationalPoints.map D.ξ x) := by
  let X := baseChangeCoeffEquiv F Ω D.T.toGrp x
  obtain ⟨w, ⟨g, -, hw⟩, he⟩ := D.weyl.lift _ (normalizer_range D.u n)
  have hX : w X = X := by
    have : Mono D.t.hom.hom := D.maxT.2.1.mono_overHom
    apply (cancel_mono D.t.hom.hom).mp
    change affinePointsTarget D.T.toGrp D.t 𝔸 (w X) = affinePointsTarget D.T.toGrp D.t 𝔸 X
    rw [hw]
    obtain ⟨v, hv⟩ := (baseChangeCoeffEquiv F Ω D.G).surjective
      (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 g)
    dsimp only [X]
    rw [← hv, ← baseChangeCoeffEquiv_map, MulAut.conj_apply, ← map_mul,
      Subgroup.mem_center_iff.mp hx v, map_mul, mul_inv_cancel_right]
  have h := he X
  rw [hX] at h
  apply (baseChangeCoeffEquiv F Ω D.H).injective
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, baseChangeCoeffEquiv_map]
  simpa only [X, diagramExtensionPoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply, MulAut.conj_apply] using h

/-- Centrality of the geometric quotient cocharacter with respect to the
full target group. -/
theorem quotient_central (D : DiagramReference F)
    (ν : cocharacterLattice ((CommGroupScheme.baseChange β).obj D.T))
    (hν : IsCentral (CommGroupScheme.groupHom ν ≫ (𝔹).map D.t)) :
    IsCentral (CommGroupScheme.groupHom ν ≫ D.ξ ≫ (𝔹).map D.u) := by
  let := D.redH.smooth
  let := D.redH.isAffineHom
  have hm := (maximalTorusBaseChange F Ω _ _ D.u D.maxU.1 D.maxU.2.1).mp D.maxU
  rw [← Category.assoc]
  apply central_of_normalizer (D.redH.baseChange_of_algebraicExtension (K := Ω)) _ hm
    (Additive.ofMul (CommGroupScheme.groupHom ν ≫ D.ξ))
  intro n z
  have h := hν.map_mem_center z
  rw [rationalPoints.map_comp_apply] at h
  change MulAut.conj n.val (rationalPoints.map
    ((CommGroupScheme.groupHom ν ≫ D.ξ) ≫ (𝔹).map D.u) z) = rationalPoints.map
      ((CommGroupScheme.groupHom ν ≫ D.ξ) ≫ (𝔹).map D.u) z
  rw [rationalPoints.map_comp_apply, rationalPoints.map_comp_apply]
  exact quotient_fixed D _ h n

/-- A rational central cocharacter of the source remains central in the
ambient target after projection to the matching torus. -/
theorem central (P : DiagramIntegralPair D ε) (x : cocharacterLattice P.S)
    (hx : IsCentral (CommGroupScheme.groupHom x ≫ P.s)) :
    IsCentral (CommGroupScheme.groupHom x ≫ P.π ≫ P.b ≫ P.k) := by
  let a := (𝔹).map (CommGroupScheme.groupHom x)
  let c := CommGroupScheme.groupHom P.c.hom
  let ν := cocharacterLattice.baseChange β P.S x ≫ P.c.hom
  have hν : CommGroupScheme.groupHom ν = (Gm.baseChangeIso β).inv ≫ a ≫ c := by
    change ((Gm.baseChangeIso β).inv ≫ a) ≫ c = _
    rw [Category.assoc]
  have hs := hx.baseChange β
  rw [Functor.map_comp] at hs
  have ht : IsCentral (CommGroupScheme.groupHom ν ≫ (𝔹).map D.t) := by
    have hg := P.conjG
    unfold GeometricLie.ConjugatesTori at hg
    rw [hν, Category.assoc, Category.assoc]
    dsimp only [c]
    rw [hg, ← Category.assoc a, hs.comp_innerIso_hom]
    exact hs.comp _
  have hu := (quotient_central D ν ht).comp (Gm.baseChangeIso β).hom
  rw [hν, Category.assoc, Iso.hom_inv_id_assoc] at hu
  let := GaloisCocharacterDescent.faithful_algebraPullback F Ω
  apply IsCentral.of_faithful_baseChange β
  rw [Functor.map_comp, Functor.map_comp]
  have hh := P.conjH
  unfold GeometricLie.ConjugatesTori at hh
  let n := GeometricLie.sectionOver Ω (D.Hsc.affinePointsTarget (D.l ≫ D.j) 𝔸 P.h)
  have hd : CommGroupScheme.groupHom P.d.inv ≫ CommGroupScheme.groupHom P.d.hom =
      𝟙 (baseChanged F Ω D.U.toGrp) :=
    congrArg CommGroupScheme.groupHom P.d.inv_hom_id
  have hi : CommGroupScheme.groupHom P.d.inv ≫ (𝔹).map (P.b ≫ P.k) ≫
      ((baseChanged F Ω D.H).innerIso n).hom = (𝔹).map D.u := by
    erw [← hh, ← Category.assoc, hd, Category.id_comp]
  have he : (a ≫ (𝔹).map P.π ≫ (𝔹).map (P.b ≫ P.k)) =
      (a ≫ c) ≫ D.ξ ≫ (𝔹).map D.u := by
    apply (cancel_mono ((baseChanged F Ω D.H).innerIso n).hom).mp
    rw [hu.comp_innerIso_hom]
    erw [P.compare]
    simp only [Category.assoc, hi]
    rfl
  rw [he]
  exact hu

/-- The map on integral central cocharacters induced by the matching
quotient. Centrality on the right is taken in the entire target group. -/
def centralProjection (P : DiagramIntegralPair D ε) :
    centralCocharacters P.s →ₗ[ℤ] centralCocharacters (P.b ≫ P.k) :=
  ((RealTorusSpace.cocharacterMapInt (Additive.ofMul P.π)).comp
    (centralCocharacters P.s).subtype).codRestrict _ fun x => by
      change IsCentral ((CommGroupScheme.groupHom x.val ≫ P.π) ≫ P.b ≫ P.k)
      rw [Category.assoc]
      exact P.central x.val x.property

end DiagramIntegralPair

attribute [local instance] twistedLeviTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {T : TwistedLeviModel A U m}
  {H : Type z} [Group H] [TopologicalSpace H] {r : rationalPoints G →* H} {j : Y → H}
  {Q : DiagramUnramified O ε} {P : CentralizerPoint T r j}

/-- The original parabolic direction satisfies the centrality condition
on the endoscopic side. -/
theorem DiagramOriginalDirection.projected_central (V : DiagramOriginalDirection Q P) :
    IsCentral (CommGroupScheme.groupHom V.x ≫ Q.torus.w ≫ Q.pair.π ≫ Q.pair.b ≫ Q.pair.k) := by
  have h := V.central
  rw [← Category.assoc] at h ⊢
  exact Q.pair.central (Additive.ofMul (CommGroupScheme.groupHom V.x ≫ Q.torus.w)) h


end Langlands.Endoscopy.Weighted
