import Langlands.Endoscopy.Weighted.FrameLeviCover
import Langlands.Endoscopy.Weighted.FaceCell
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.RelativeLevi.DynamicProof

/-! # The integral model on a prescribed frame cover -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.FrameLeviCover
open GroupScheme Langlands.AlgebraicGeometry.PointTopology
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M R : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {V : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit V} {m : M ⟶ G} {T : TwistedLeviModel V U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {f : R ⟶ P.D} (B : FrameLeviCover f) (C : CentralizerModel P)

/-- A parabolic presentation with the model torus in the smaller Levi,
and a model with integral maximal torus on the given derived cover. -/
structure Level where
  parabolic : GroupScheme (Spec (CommRingCat.of F))
  p : parabolic ⟶ P.D
  l : R ⟶ parabolic
  par : IsRelativeParabolicSubgroup p
  lev : IsRelativeLeviSubgroup l
  face : l ≫ p = f
  r : R ⟶ M
  lower : f ≫ P.incl = r ≫ m
  t : C.torus.toGrp ⟶ R
  torus : t ≫ f = C.t
  S : LocalFieldIntegralModel F B.C
  red : IsReductive S.group
  hom : S.Hom C.model (B.π ≫ B.d)
  level : C.model.integralPoints.comap (rationalPoints.map (B.π ≫ B.d)) = S.integralPoints
  Z : CommGroupScheme (Spec (CommRingCat.of F))
  z : Z.toGrp ⟶ B.P
  maximal : IsMaximalTorus (z ≫ B.j)
  model : LocalFieldIntegralModel F Z.toGrp
  reductive : IsReductive model.group
  integral : model.Hom S (z ≫ B.j)

/-- The only incidence condition beyond the map into the original Levi
is containment of the given integral maximal torus. -/
theorem exists_level (r : R ⟶ M) (hr : f ≫ P.incl = r ≫ m)
    (ht : SubgroupFunctor.range C.t ≤ SubgroupFunctor.range f) : Nonempty (B.Level C) := by
  have hD : IsConnectedReductive P.D := IsConnectedReductive.of_iso C.model.genericIso.symm
    (C.reductive.isConnectedReductive_algebraMap F)
  obtain ⟨ν, hν⟩ := B.split.1.exists_cocharacter_centralizer_eq B.a
  let χ := CommGroupScheme.groupHom ν ≫ B.a
  have hZ : (Dynamic.centralizer χ).IsRepresentedBy f := hν.symm ▸ B.levi
  have hp := Dynamic.Affine.isRepresentedBy_parabolicHom χ
  have hu := Dynamic.Affine.isRepresentedBy_unipotentHom χ
  obtain ⟨hP, -, hL⟩ := dynamicRelativeLevi _ _ _ _ _ χ _ _ _ hD.isReductive hp hu hZ
  have hle := hZ.2.le.trans (Dynamic.centralizer_le_parabolic χ)
  let l := hp.factorHom f hle
  have hl : l ≫ Dynamic.Affine.parabolicHom χ = f := hp.factorHom_comp _ _
  obtain ⟨t, ht'⟩ := hZ.exists_comp_eq C.t (ht.trans hZ.2.le)
  obtain ⟨S, hS, ⟨φ⟩, hlev, Z, a, g, ha, hg, N, hN, hz⟩ :=
    simplyConnectedCoverModel C.model C.reductive C.t C.maximal.1 C.torusModel
      C.torusReductive ⟨C.torusIntegral⟩ B.d B.π B.cover
  have hm : SubgroupFunctor.range a ≤ (SubgroupFunctor.range f).comap (B.π ≫ B.d) := by
    intro Y x hx
    obtain ⟨y, rfl⟩ := hx
    refine ⟨y ≫ (g ≫ t).hom.hom, ?_⟩
    have he : (g ≫ t) ≫ f = a ≫ B.π ≫ B.d := by rw [Category.assoc, ht', hg]
    have e := congrArg (fun u => y ≫ u.hom.hom) he
    simp only [Grp.comp_hom_hom, Category.assoc] at e ⊢
    exact e
  obtain ⟨z, hzt⟩ := B.square.represents.exists_comp_eq a hm
  rw [← hzt] at ha hz
  exact ⟨_, _, l, hP, hL l hl, hl, r, hr, t, ht', S, hS, φ, hlev, Z, z, ha, N, hN,
    Classical.choice hz⟩

theorem level_iff : Nonempty (B.Level C) ↔
    (∃ r : R ⟶ M, f ≫ P.incl = r ≫ m) ∧ SubgroupFunctor.range C.t ≤ SubgroupFunctor.range f := by
  constructor
  · rintro ⟨L⟩
    refine ⟨⟨L.r, L.lower⟩, ?_⟩
    rw [← L.torus]
    exact SubgroupFunctor.range_comp_le _ _
  · rintro ⟨⟨r, hr⟩, ht⟩
    exact B.exists_level C r hr ht

namespace Level
variable {B C} (L : B.Level C) [IsAffineHom R.X.hom]

def levi : CentralizerLevi C where
  R := R
  affine := inferInstance
  parabolic := L.parabolic
  p := L.p
  l := L.l
  isParabolic := L.par
  isLevi := L.lev
  tR := L.t
  torus := by rw [L.face, L.torus]
  rM := L.r
  inLevi := by rw [← Category.assoc, L.face, L.lower]

def cover : CentralizerCover L.levi where
  derived := B.D
  d := B.d
  cover := B.C
  affine := B.cover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  πD := B.π
  isCover := B.cover
  model := L.S
  reductive := L.red
  level := L.level
  leviSc := B.P
  leviAffine := B.red.isAffineHom
  iR := B.j
  representsR := by
    rw [show L.levi.l ≫ L.levi.p = f from L.face]
    exact B.square.represents
  πR := B.f
  leviMap := by rw [show L.levi.l ≫ L.levi.p = f from L.face, ← B.square.commutes]

def torusModel : L.cover.TorusModel where
  S := L.S
  reductive := L.red
  hom := L.hom
  level := rfl
  torus := L.Z
  tR := L.z
  maximal := L.maximal
  torusModel := L.model
  torusReductive := L.reductive
  torusIntegral := L.integral

end Level
end Langlands.Endoscopy.Weighted.FrameLeviCover
