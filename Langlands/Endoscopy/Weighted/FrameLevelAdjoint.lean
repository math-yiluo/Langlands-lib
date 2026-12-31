import Langlands.Endoscopy.Weighted.FrameLevelCover
import Langlands.Endoscopy.Weighted.CommonPinnedPosition

/-! # The pinned adjoint quotient of a frame level -/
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

variable {B C} (L : B.Level C)
  {M₀ : DiagramPinned F (SeparableClosure F)} (e : M₀.group ≅ B.P)

namespace Level

private theorem preimage : ∃ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ B.C,
    (Dynamic.centralizer χ).IsRepresentedBy (e.hom ≫ B.j) := by
  obtain ⟨ν, hν⟩ := B.split.1.exists_cocharacter_centralizer_eq B.a
  let χ := CommGroupScheme.groupHom ν ≫ B.a
  have hZ : (Dynamic.centralizer χ).IsRepresentedBy f := hν.symm ▸ B.levi
  have hr : ((SubgroupFunctor.range f).comap (B.π ≫ B.d)).IsRepresentedBy (e.hom ≫ B.j) := by
    refine ⟨?_, (SubgroupFunctor.range_iso_comp e _).trans B.square.represents.2⟩
    have : Mono B.j.hom.hom := B.square.represents.1
    have : IsIso e.hom.hom.hom := (inferInstance : IsIso ((Grp.forget _).mapIso e).hom)
    rw [Grp.comp_hom_hom]
    infer_instance
  obtain ⟨_, h, _⟩ := CoverPreimage.exists_preimage_cocharacter B.cover χ hZ hr
  exact ⟨_, h⟩

/-- A pinned action on the original cover with both integral projections.
The last field records what is needed to transport the integral torus. -/
structure Adjoint where
  target : DiagramPinned F (SeparableClosure F)
  pinned : LiePinnedCover M₀ target
  face : pinned.Face
  model : LocalFieldIntegralModel F target.group
  quotient : RationalLie.CoverLieMotion.CommonAdjoint L.hom model
  projects : e.hom ≫ B.j ≫ (B.π ≫ B.d) ≫ quotient.p = pinned.i ≫ pinned.π
  isogeny : IsCentralIsogeny ((B.π ≫ B.d) ≫ quotient.p)
  ground : M₀.pin.inclusion ≫ pinned.i ≫ pinned.π =
    CommGroupScheme.groupHom pinned.torus ≫ target.pin.inclusion

theorem exists_adjoint [CharZero F] (ext : PinnedLeviExtensionStatement) (ch : M₀.RationalChamber) :
    Nonempty (L.Adjoint e) := by
  obtain ⟨χ, hχ⟩ := preimage e
  have hs := B.cover.isSimplyConnectedCover.isSimplyConnected.isSemisimple
  obtain ⟨N, V₁, j₁, hj, ⟨d⟩, he⟩ := ext _ M₀ _ χ hs ch hχ
  have hπ := V₁.isogeny.iso_comp j₁
  have ha := Weighted.CoverLieMotion.adjoint_of_isogeny hπ hs V₁.adjoint
  obtain ⟨H₁, Q₁, hq⟩ := RationalLie.CoverLieMotion.exists_common B.cover L.hom
    C.reductive L.red ha
  refine ⟨N, V₁, d, H₁, Q₁, ?_, hq.symm ▸ hπ, he⟩
  rw [hq, ← Category.assoc e.hom, ← Category.assoc, hj]

/-- Containment of the integral covering torus in the prescribed pinned torus. -/
def Placed : Prop := ∃ b : L.Z.toGrp ⟶ M₀.pin.torus.toGrp, L.z = b ≫ M₀.pin.inclusion ≫ e.hom

/-- It suffices to check the incidence after projection to the centralizer.
Keep the given Levi while choosing the integral torus on the derived cover. -/
theorem exists_placed [IsAffineHom R.X.hom]
    (t : M₀.pin.torus.toGrp ⟶ C.torus.toGrp)
    (ht : M₀.pin.inclusion ≫ e.hom ≫ B.f ≫ f = t ≫ C.t) :
    ∃ L' : B.Level C, L'.levi = L.levi ∧ L'.Placed e := by
  obtain ⟨S, hS, ⟨φ⟩, hlev, Z, a, g, ha, hg, N, hN, hz⟩ :=
    simplyConnectedCoverModel C.model C.reductive C.t C.maximal.1 C.torusModel
      C.torusReductive ⟨C.torusIntegral⟩ B.d B.π B.cover
  let u := e.hom ≫ B.j
  have : Mono u.hom.hom := by
    have : Mono B.j.hom.hom := B.square.represents.1
    have : IsIso e.hom.hom.hom := (inferInstance : IsIso ((Grp.forget _).mapIso e).hom)
    rw [show u = e.hom ≫ B.j from rfl, Grp.comp_hom_hom]
    infer_instance
  have hu : ((SubgroupFunctor.range f).comap (B.π ≫ B.d)).IsRepresentedBy u :=
    ⟨inferInstance, (SubgroupFunctor.range_iso_comp e _).trans B.square.represents.2⟩
  have hm : SubgroupFunctor.range a ≤ (SubgroupFunctor.range f).comap (B.π ≫ B.d) := by
    rw [← SubgroupFunctor.range_comp_le_iff, hg, ← L.torus, ← Category.assoc]
    exact SubgroupFunctor.range_comp_le _ _
  obtain ⟨z, hzt⟩ := hu.exists_comp_eq a hm
  have hpin : M₀.pin.inclusion ≫ u ≫ B.π ≫ B.d = t ≫ C.t := by
    rw [show u = e.hom ≫ B.j from rfl, Category.assoc e.hom, B.square.commutes, ht]
  have hzz : z ≫ u ≫ B.π ≫ B.d = g ≫ C.t := by rw [← Category.assoc, hzt, hg]
  have hr : (SubgroupFunctor.range M₀.pin.inclusion).IsRepresentedBy M₀.pin.inclusion :=
    ⟨M₀.closed_torus.mono_overHom, rfl⟩
  have hle : SubgroupFunctor.range z ≤ SubgroupFunctor.range M₀.pin.inclusion := by
    have : Mono B.d.hom.hom := B.cover.isDerivedSubgroup.1.mono_overHom
    have hM := IsConnectedReductive.of_fieldExtension (K := SeparableClosure F)
      M₀.pin.isConnectedReductive
    rw [← maximalTorusCentralizer F M₀.group hM _ _ M₀.maximal_ground,
      ← torusCentralizer_comp_comap_of_mono _ u,
      ← B.cover.isSimplyConnectedCover.isCentralIsogeny.torusCentralizer_comap M₀.maximal_ground.1,
      ← torusCentralizer_comp_comap_of_mono _ B.d,
      ← SubgroupFunctor.range_comp_le_iff, ← SubgroupFunctor.range_comp_le_iff,
      ← SubgroupFunctor.range_comp_le_iff]
    simp only [Category.assoc, hzz, hpin]
    exact (SubgroupFunctor.range_comp_le g C.t).trans
      (range_le_torusCentralizer_of_factor _ C.t t rfl)
  obtain ⟨b, hb⟩ := hr.exists_comp_eq z hle
  have he : (z ≫ e.hom) ≫ B.j = a := by rw [Category.assoc]; exact hzt
  rw [← he] at ha hz
  let L' : B.Level C :=
    { L with
      S := S
      red := hS
      hom := φ
      level := hlev
      Z := Z
      z := z ≫ e.hom
      maximal := ha
      model := N
      reductive := hN
      integral := Classical.choice hz }
  exact ⟨L', rfl, b, by change z ≫ e.hom = _; rw [← hb, Category.assoc]⟩

namespace Adjoint
variable {L e} (Q : L.Adjoint e)

/-- The pinning and a finite unramified splitting stage are obtained from
the torus on the covering group, independently of the regular element. -/
theorem pinning (h : L.Placed e) :
    ∃ p : LiePinnedModel Q.target Q.model, Nonempty p.SplitStage := by
  obtain ⟨b, hb⟩ := h
  let l : L.Z ⟶ Q.target.pin.torus := Additive.ofMul b ≫ Q.pinned.torus
  have hl : (L.z ≫ B.j) ≫ (B.π ≫ B.d) ≫ Q.quotient.p =
      CommGroupScheme.groupHom l ≫ Q.target.pin.inclusion := by
    rw [hb, Category.assoc, Category.assoc, Category.assoc, Q.projects, Q.ground]
    exact (Category.assoc b _ _).symm
  have hs := B.cover.isSimplyConnectedCover.isSimplyConnected.isSemisimple
  have ht := IsIsogeny.isIsogeny_torusRestriction hs.isConnectedReductive
    Q.pinned.adjoint.isSemisimple.isConnectedReductive L.maximal Q.target.maximal_ground _
    Q.isogeny.isIsogeny l hl
  obtain ⟨p₁⟩ := LiePinnedModel.of_isogeny Q.quotient.original.isReductive_target L.model
    L.reductive (L.integral.comp (L.hom.comp Q.quotient.q)) _ ht hl
  exact ⟨p₁, p₁.exists_stage⟩

end Adjoint
end Level
end Langlands.Endoscopy.Weighted.FrameLeviCover
