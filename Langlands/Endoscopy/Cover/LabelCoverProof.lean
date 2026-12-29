import Langlands.Endoscopy.Cover.LabelCover
import Langlands.Endoscopy.Cover.LabelTransitionProof
import Langlands.Endoscopy.Cover.BorelPresentationProof
import Langlands.Endoscopy.Cover.RationalFactorizationProof
import Langlands.Endoscopy.Cover.TorusConjugationProof
import Langlands.Endoscopy.Cover.CoverSquareProof

/-! # Restricting the double cover on rational points to the chosen torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality
open GroupScheme.AlgebraicFundamentalGroup

universe u v r s

namespace LabelCover

section
variable {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  [AddCommGroup M] [AddCommGroup N] {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
  {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
  {T G C U : Type r} [CommGroup T] [Group G] [Group C] [CommGroup U]
  [TopologicalSpace G] [TopologicalSpace T] [TopologicalSpace C] [TopologicalSpace U]
  [IsTopologicalGroup G] [T2Space G] [IsTopologicalGroup T] [T2Space T] [LocallyCompactSpace T]
  (f : τ.IntertwiningMap ρ) (L : TorusInput ρ q T)

omit [CompactSpace Γ] in
private theorem restriction {X : Type s} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X]
    (E : GroupExtension (BarFundamental f) X G) (hc : E.inl.range ≤ Subgroup.center _)
    (hE : TopologicalGroup.IsSES E.inl E.rightHom)
    (i : C →* X) (j : L.Total →* X) (c : C →* G) (d : T →* G)
    (hi : Continuous i) (hic : E.rightHom.comp i = c) (hj : Continuous j)
    (ho : Over L.row E (familyKernelMap f (MonoidHom.id _)).toMonoidHom d j)
    (p : HyperCocycle f) (hp : p ^ 2 = 1) :
    let x := hyperCharacter f p hp
    let R := finiteExtension E hc x
    let a := toFinitePushout E hc x
    TopologicalGroup.IsSES R.inl R.rightHom ∧ R.inl.range ≤ Subgroup.center _ ∧
    IsCoveringMap R.rightHom ∧ Continuous (a.comp i) ∧ R.rightHom.comp (a.comp i) = c ∧
    ∃ hz : HyperCocycle.fst f p ^ 2 = 1,
      let y := signEvaluation (HyperCocycle.fst f p) hz
      ∃! g : FinitePushout L.row L.central y →ₜ* FinitePushout E hc x,
        CartesianCover R (finiteExtension L.row L.central y) d g.toMonoidHom ∧
        ∀ t, g (toFinitePushout L.row L.central y t) = a (j t) := by
  intro x R a
  obtain ⟨ht,h₂,_,hr,he,hcov,ha,hk,_⟩ := finitePushout _ _ _ E hc hE 2 x
  have hz : HyperCocycle.fst f p ^ 2 = 1 := by rw [← map_pow, hp, map_one]
  refine ⟨he,hr,hcov,ha.comp hi,hic,hz,?_⟩
  intro y
  obtain ⟨hl,hD,-⟩ := dualPullbackExact _ _ T (negativeDifferential ρ q)
    (unitaryCorrespondence ρ q L.llc L.ordinary) L.lifting
  let z : L.Total →ₜ* FinitePushout E hc x := ⟨a.comp j,ha.comp hj⟩
  have h : Over L.row R y.toMonoidHom d z.toMonoidHom := by
    refine ⟨fun k => ?_, ho.2⟩
    change a (j (L.row.inl k)) = R.inl (y k)
    rw [ho.1]
    exact hk _
  exact coverSquare _ _ _ _ _ _ L.row R L.central hr hD he y d z h

omit [CompactSpace Γ] in
private theorem assemble {X I : Type*} [Group X] [TopologicalSpace X] [Group I]
    [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X]
    (E : GroupExtension (BarFundamental f) X G) (hcen : E.inl.range ≤ Subgroup.center _)
    (hE : TopologicalGroup.IsSES E.inl E.rightHom) (i₀ : I →* X) (e : C →* I)
    (he : Function.Surjective e) (j : L.Total →* X) (c : C →* G) (d : T →* G)
    (hi : Continuous (i₀.comp e)) (hic : E.rightHom.comp (i₀.comp e) = c) (hj : Continuous j)
    (ho : Over L.row E (familyKernelMap f (MonoidHom.id _)).toMonoidHom d j)
    (cmp : ∀ (p p' : HyperCocycle f) (hp : p ^ 2 = 1) (hp' : p' ^ 2 = 1),
      hyperClass f p = hyperClass f p' →
      let x := hyperCharacter f p hp
      let x' := hyperCharacter f p' hp'
      let R := finiteExtension E hcen x
      let R' := finiteExtension E hcen x'
      let a := toFinitePushout E hcen x
      let a' := toFinitePushout E hcen x'
      ∃! F : FinitePushout E hcen x ≃ₜ* FinitePushout E hcen x',
        (∀ z, F (R.inl z) = R'.inl z) ∧
        (∀ y, R'.rightHom (F y) = R.rightHom y) ∧
        (∀ g, F (a (i₀ g)) = a' (i₀ g)) ∧ ∀ t, F (a (j t)) = a' (j t)) :
    HasLabelCovers f L E hcen (i₀.comp e) j c d := by
  intro p hp x R a
  have hr := restriction f L E hcen hE (i₀.comp e) j c d hi hic hj ho p hp
  refine ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2,?_⟩
  intro p' hp' hclass x' R' a'
  refine Exists.elim (cmp p p' hp hp' hclass) fun F hF => ?_
  refine ⟨F,⟨hF.1.1,hF.1.2.1,fun g => hF.1.2.2.1 (e g),hF.1.2.2.2⟩,?_⟩
  intro F' hF'
  refine hF.2 F' ⟨hF'.1,hF'.2.1,?_,hF'.2.2.2⟩
  intro b
  obtain ⟨g,rfl⟩ := he b
  exact hF'.2.2.1 g

private theorem fromPresentation {H : Type s} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    (J : TorusInput τ q U) (P : TorusPresentation U H G T) (e : C ≃ₜ* P.torus.ker)
    (c : C →* G) (d : T →* G) (w : U →ₜ* T) (hw : w.toMonoidHom = P.torusMap)
    (hn : IsNaturalTorusLLC f q L.llc J.llc w)
    (hP : TopologicalGroup.IsSES P.row.inl P.row.rightHom) (ht : Continuous P.torus)
    (hs : Continuous P.sectionHom) (hc : ∀ g, P.row.rightHom (e g).val = c g)
    (hd : ∀ t, P.row.rightHom (P.sectionHom t) = d t) :
    let D := L.fullRow f
    ∃ σ, IsTorusSplitting f q (MonoidHom.id _) L.llc J.llc w L.ordinary L.lifting σ ∧
    ∃ hσ : D.rightHom.comp σ = P.torusMap,
      let E := P.extension D σ hσ
      let i := (P.scLift D σ hσ).comp e.toMonoidHom
      let j := (P.torusLift D σ hσ).comp
        (toFamily f q (MonoidHom.id _) L.llc L.ordinary).toMonoidHom
      ∃ hcen : E.inl.range ≤ Subgroup.center _, HasLabelCovers f L E hcen i j c d := by
  intro D
  have tsp := torusSplitting f q (MonoidHom.id _) L.llc J.llc w L.ordinary
    L.lifting J.ordinary hn
  have hl := tsp.1
  refine Exists.elim tsp.2.2.2 fun σ hspl => ?_
  have hσ := hspl.1
  have h : D.rightHom.comp σ = P.torusMap := hσ.2.1.trans hw
  refine ⟨σ,hσ,h,?_⟩
  intro E i j
  have hpres := presentation _ _ _ _ _ _ P D σ h hP tsp.2.1 ht hs hσ.1
  have htg := hpres.1
  have h₂ := hpres.2.1
  have hlc := hpres.2.2.1
  have hcen := hpres.2.2.2.1
  have hE := hpres.2.2.2.2.1
  have hi := hpres.2.2.2.2.2.1
  have hic := hpres.2.2.2.2.2.2.1
  have hj := hpres.2.2.2.2.2.2.2.1
  have hjd := hpres.2.2.2.2.2.2.2.2.1
  have hjk := hpres.2.2.2.2.2.2.2.2.2.1
  let m := toFamily f q (MonoidHom.id _) L.llc L.ordinary
  have ho : Over L.row E (familyKernelMap f (MonoidHom.id _)).toMonoidHom d j := by
    constructor
    · intro k
      have hk : m (L.row.inl k) = D.inl (familyKernelMap f (MonoidHom.id _) k) := by
        apply Subtype.ext
        refine Prod.ext rfl ?_
        apply PontryaginDual.ext
        intro x
        exact congrArg k x.property
      exact (congrArg (P.torusLift D σ h) hk).trans (DFunLike.congr_fun hjk _)
    · intro t
      exact (DFunLike.congr_fun hjd (m t)).trans (hd _)
  have hci : E.rightHom.comp i = c := MonoidHom.ext fun g =>
    (DFunLike.congr_fun hic (e g)).trans (hc g)
  refine ⟨hcen, ?_⟩
  exact assemble f L E hcen hE (P.scLift D σ h) e.toMonoidHom e.surjective j c d
    (hi.comp e.continuous) hci (hj.comp m.continuous) ho
    (labelTransition P f L J w σ h hσ hcen 2)

end
end LabelCover

private theorem getPresentation (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [T2Space F] [LocallyCompactSpace F] [SecondCountableTopology F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (a : Choice F G)
    (hq : IsQuasiSplit G) (ha : IsAdmissibleChoice F G a) :
    ∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H),
      IsTopologicalGroup H ∧ T2Space H ∧ LocallyCompactSpace H ∧
      ∃ (P : TorusPresentation (TorusPoints F a.scTorus) H (ReductivePoints F G) (TorusPoints F a.torus))
        (e : ReductivePoints F a.cover ≃ₜ* P.torus.ker), IsAdmissiblePresentation F G a P e := by
  obtain ⟨A,hA⟩ := torusConjugation F G a
  have h := (borelPresentation.{u,u} F G hq).2 a ha (rationalFactorization F G a ha).2
    (torusConjugationPoints F G a A) hA
  have ht := h.1
  have h₂ := h.2.1
  have hl := h.2.2.1
  refine Exists.elim h.2.2.2 fun P he => ?_
  refine Exists.elim he fun e hh => ?_
  refine Exists.elim hh fun hP _ => ?_
  exact ⟨_,_,_,ht,h₂,hl,P,e,hP⟩

private theorem topologyOfPoints (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [T2Space F] [LocallyCompactSpace F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (a : Choice F G) (hG : IsConnectedReductive G) :
    IsTopologicalGroup (TorusPoints F a.torus) ∧ T2Space (TorusPoints F a.torus) ∧
    LocallyCompactSpace (TorusPoints F a.torus) ∧ IsTopologicalGroup (ReductivePoints F G) ∧
    T2Space (ReductivePoints F G) := by
  let : TopologicalSpace (CommAlgCat.of F F) := inferInstanceAs (TopologicalSpace F)
  let : IsTopologicalRing (CommAlgCat.of F F) := inferInstanceAs (IsTopologicalRing F)
  let : T2Space (CommAlgCat.of F F) := inferInstanceAs (T2Space F)
  let : LocallyCompactSpace (CommAlgCat.of F F) := inferInstanceAs (LocallyCompactSpace F)
  have hR := a.isMaximal.1.isConnectedReductive_of_fieldSplitting
  have := hR.smooth
  have := hR.isAffineHom
  have : IsAffine a.torus.toGrp.X.left := isAffine_of_isAffineHom a.torus.toGrp.X.hom
  have : IsTopologicalGroup (TorusPoints F a.torus) :=
    GroupScheme.affinePointsIsTopologicalGroup a.torus.toGrp (CommAlgCat.of F F)
  have : T2Space (TorusPoints F a.torus) :=
    GroupScheme.affinePointsT2Space a.torus.toGrp (CommAlgCat.of F F)
  have : LocallyCompactSpace (TorusPoints F a.torus) :=
    GroupScheme.affinePointsLocallyCompactSpace a.torus.toGrp (CommAlgCat.of F F)
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsTopologicalGroup (ReductivePoints F G) :=
    GroupScheme.affinePointsIsTopologicalGroup G (CommAlgCat.of F F)
  have : T2Space (ReductivePoints F G) :=
    GroupScheme.affinePointsT2Space G (CommAlgCat.of F F)
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩

/-- Construct all double covers with the same rational-point presentation. -/
theorem labelCover : LabelCoverStatement.{u,v} := by
  intro F K _ _ _ _ _ _ _ _ _ G a hG ha
  have hq : IsQuasiSplit G := by
    obtain ⟨B,j,_,hj,-⟩ := ha
    exact ⟨hG,B,j,hj⟩
  refine ⟨hq,?_⟩
  intro W _ _ _ q L J hn
  unfold LabelCoverAt
  intro f d D
  have hpoints := topologyOfPoints F G a hG
  have := hpoints.1
  have := hpoints.2.1
  have := hpoints.2.2.1
  have := hpoints.2.2.2.1
  have := hpoints.2.2.2.2
  refine Exists.elim (getPresentation F G a hq ha) fun H hg => ?_
  refine Exists.elim hg fun ig hh => ?_
  refine Exists.elim hh fun it ht => ?_
  have := ht.1
  have := ht.2.1
  have := ht.2.2.1
  refine Exists.elim ht.2.2.2 fun P he => ?_
  refine Exists.elim he fun e hP => ?_
  refine ⟨H,ig,it,ht.1,ht.2.1,ht.2.2.1,P,e,hP,?_⟩
  exact LabelCover.fromPresentation f L J P e (derivedPointsMap F G a) (maximalInclusion F G a)
    d hP.2.2.2.2.2.1.symm hn hP.2.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.1

end Langlands.Endoscopy.Cover
