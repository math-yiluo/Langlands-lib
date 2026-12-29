import Langlands.Endoscopy.Cover.LocalCover
import Langlands.Endoscopy.Cover.GeometricLiftProof
import Langlands.Endoscopy.Cover.TorusProof
import Langlands.Group.GL.LocalFieldTopology

/-! # A common splitting for the normalized local correspondence -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality TorusLLC
open GroupScheme.AlgebraicFundamentalGroup
open scoped SemidirectProduct

universe l

section
variable {F : Type} [Field F] [TopologicalSpace F] [CharZero F]
  {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  {q : W →ₜ* Gal(AlgebraicClosure F/F)} {r : Reciprocity q}
  [IsTopologicalRing F] [T2Space F] [LocallyCompactSpace F]
  (N : NormalizedFamily q r)

/-- A lift obtained for a second torus also works for the previously fixed
    splitting. The two projections to the base and all evaluations agree. -/
private theorem sameSplitting {k K : Type} [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    [TopologicalSpace k] {G : GroupScheme (Spec (CommRingCat.of k))} {h : IsConnectedReductive G}
    {a b : Choice k G} {H : Type} [Group H] [TopologicalSpace H]
    {P : TorusPresentation (TorusPoints k a.scTorus) H (ReductivePoints k G) (TorusPoints k a.torus)}
    {e : ReductivePoints k a.cover ≃ₜ* P.torus.ker} {hP : IsAdmissiblePresentation k G a P e}
    (hl : RationalLiftAt.{0,0,0,l} k K G h a b P e hP)
    {π : W →ₜ* (K ≃ₐ[k] K)} {R : CommGroupScheme (Spec (CommRingCat.of k))} (hR : IsTorus R.toGrp)
    (L : TorusInput (torusAction k K a.torus) π (TorusPoints k a.torus))
    (J : TorusInput (torusAction k K a.scTorus) π (TorusPoints k a.scTorus))
    (V : TorusInput (torusAction k K R) π (TorusPoints k R))
    (I : TorusInput (torusAction k K b.torus) π (TorusPoints k b.torus)) :
    let f := scLatticeMap k K G a
    let c := latticeProjection k K G h a
    let p := latticeProjection k K G h b
    let d := maximalInclusion k G b
    let t : TorusPoints k a.scTorus →ₜ* TorusPoints k a.torus := ⟨P.torusMap,hP.2.2.2.2.1⟩
    IsNaturalTorusLLC f π L.llc J.llc t →
    ∀ (D : PreimageTorus P d f c p L J V I) σ,
    IsTorusSplitting f π (MonoidHom.id _) L.llc J.llc t L.ordinary L.lifting σ →
    ∀ hσ : (L.fullRow f).rightHom.comp σ = P.torusMap,
    let E := P.extension (L.fullRow f) σ hσ
    ∀ hc : E.inl.range ≤ Subgroup.center _,
      MaximalTorusLiftAt P d f c p L J V I D σ hσ (latticeProjection_sc k K G h a) hc ∧
      DirectPushouts.{l} I.row I.central (changeKernel E hc (barToPseudo k K G h a)) (torusKernelHom p) d := by
  intro f c p d t hn D σ hsp hσ E hc
  obtain ⟨τ,htp,hτ,hcov⟩ := hl W π R hR L J V I hn D
  have heq : τ = σ := by
    apply MonoidHom.ext
    intro u
    apply Subtype.ext
    refine Prod.ext (DFunLike.congr_fun (hτ.trans hσ.symm) u) ?_
    apply PontryaginDual.ext
    intro x
    exact Circle.ext (congrArg Units.val ((htp.2.2 u x).trans (hsp.2.2 u x).symm))
  subst τ
  obtain ⟨_,_,hm,hx⟩ := hcov
  exact ⟨hm,hx⟩

/-- Use naturality on the three projections and on the simply connected
    torus map. The evaluation law identifies every resulting splitting. -/
private theorem commonCover (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsQuasiSplit G)
    (a : Choice F G) (A : AutomorphicAction a.torus.toGrp a.cover)
    [IsTopologicalGroup (ReductivePoints F a.cover ⋊[torusConjugationPoints F G a A] TorusPoints F a.torus)]
    [T2Space (ReductivePoints F a.cover ⋊[torusConjugationPoints F G a A] TorusPoints F a.torus)]
    [LocallyCompactSpace (ReductivePoints F a.cover ⋊[torusConjugationPoints F G a A] TorusPoints F a.torus)]
    (P : TorusPresentation (TorusPoints F a.scTorus)
      (ReductivePoints F a.cover ⋊[torusConjugationPoints F G a A] TorusPoints F a.torus)
      (ReductivePoints F G) (TorusPoints F a.torus))
    (e : ReductivePoints F a.cover ≃ₜ* P.torus.ker) (hP : IsAdmissiblePresentation F G a P e)
    (hb : ∀ b : Choice F G, ∃ (R : CommGroupScheme (Spec (CommRingCat.of F)))
      (_ : IsTorus R.toGrp) (D : GeometricPreimage a A b R),
      ∀ (K : Type) [Field K] [Algebra F K] [IsSepClosure F K],
        RealizesPreimage.{0,0} F K G hG.isConnectedReductive a b A R D P ∧
        RationalLiftAt.{0,0,0,l} F K G hG.isConnectedReductive a b P e hP) :
    CommonCover.{l} N G hG.isConnectedReductive a P e hP := by
  intro dT dU L J f t
  have hn : IsNaturalTorusLLC f q L.llc J.llc t := by
    intro z z' hz u
    have ht : t u = scPointsMap F G a u := DFunLike.congr_fun hP.2.2.2.2.2.1 u
    rw [ht]
    exact N.natural a.scTorus a.scPreimage_isTorus a.torus a.isMaximal.1 a.scToTorus z z' hz u
  have hq := (quasiSplit F (AlgebraicClosure F) G hG a).2 _ P e hP W q
    L.llc J.llc L.ordinary L.lifting J.ordinary hn
  refine hq.elim fun σ hs => hs.2.elim fun hσ hboth => ?_
  refine Exists.intro σ (And.intro hs.1 (Exists.intro hσ ?_))
  intro E z
  refine And.intro hboth (Exists.intro hboth.2.choose ?_)
  intro b
  refine (hb b).elim fun R h₀ => h₀.elim fun hR h₁ => h₁.elim fun Q hQ => ?_
  have hh := hQ (AlgebraicClosure F)
  refine Exists.intro R (Exists.intro hR ?_)
  intro dR dS V I c p d
  have hd := hh.1 W q L J V I
    (N.natural a.scTorus a.scPreimage_isTorus R hR Q.i)
    (N.natural R hR b.torus b.isMaximal.1 Q.r)
    (N.natural R hR a.torus a.isMaximal.1 Q.t)
  exact hd.elim fun D _ => ⟨D,sameSplitting hh.2 hR L J V I hn D σ hs.1 hσ hboth.2.choose⟩

variable [SecondCountableTopology F]

/-- Choose the presentation independently of the torus to be lifted. -/
private theorem localCoverAt (hr : IsWeilReciprocity q r)
    (hn : ∃! L : Correspondence q, IsNormalizedTorusLLC q r L) : LocalCoverAt.{l} q r := by
  obtain ⟨L,hL,hu⟩ := hn
  let N : NormalizedFamily q r := ⟨L,hr,hL,hu⟩
  refine ⟨N,?_,?_⟩
  · intro T hT hd
    exact (torusCover F (AlgebraicClosure F) T hT).2 W q _ (N.ordinary T hT) hd
  · intro G hG
    obtain ⟨hex,h⟩ := geometricLift.{0,0,l} F G hG
    refine ⟨hex,?_⟩
    intro a ha
    obtain ⟨A,_,_,ht,h₂,hl,P,e,hP,_,_,_,_,_,hb⟩ := h a ha
    exact ⟨_,_,_,ht,h₂,hl,P,e,hP,commonCover N G hG a A P e hP hb⟩

end

/-- Apply the ordinary local correspondence with its prescribed reciprocity
    at each of the three Weil projections. -/
theorem localCover : LocalCoverStatement.{l} := by
  rintro ⟨hn,ha,ht,hr,hc⟩
  refine ⟨?_,localCoverAt ha.1 hr,localCoverAt ha.2 hc⟩
  intro F _ _ _ _ _
  have := LocalFieldTopology.secondCountableTopology F
  obtain ⟨r,hg,_⟩ := (hn F).1
  exact ⟨r,hg,localCoverAt ((hn F).2 r hg) (ht F r hg)⟩

end Langlands.Endoscopy.Cover
