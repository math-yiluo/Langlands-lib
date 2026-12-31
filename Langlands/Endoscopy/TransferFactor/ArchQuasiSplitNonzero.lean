import Langlands.Endoscopy.TransferFactor.ArchIndependenceReduction
import Langlands.Endoscopy.TransferFactor.QuasiSplitPartNonzero

/-! # Nonvanishing of the four-term product at infinity -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch

universe u

/-- After base change a root taking the value `1` would contradict the centralizer bound.
This applies to both tori of a matching pair. -/
private theorem root_ne_one {F K : Type u} [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
    (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (t : affinePoints T.toGrp (CommAlgCat.of F F))
    (hcent : CentralizerLeImage F K i (affinePointsTarget T.toGrp i (CommAlgCat.of F F) t))
    (α : splitCharacters F K T) (hα : α ∈ rootFinset K i) :
    rootValue (pointValues F K T t) α ≠ 1 := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : Smooth G.X.hom := hG.smooth
  have hGK := hG.baseChange_fieldPoint (algebraBaseMap F K)
  have := hGK.isAffineHom
  have hiK : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i) :=
    (maximalTorusBaseChange F K G T i hi.1 hi.2.1).1 hi
  have : IsClosedImmersion
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom.left := hiK.2.1
  have hTK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (k := F) (E := K) T hi.1
  obtain ⟨J, _, P, hP, -⟩ := rootDatumExistence K _ hGK _ hTK _ hiK
  have hcentK : ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X,
      x * ((basePoints F K T.toGrp).symm (GaloisPoint.extend F K _ t) ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom) =
        ((basePoints F K T.toGrp).symm (GaloisPoint.extend F K _ t) ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom) * x →
      x ∈ (SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map i)).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
    intro x hx
    have h1 := (commute_iff_basePoints i (GaloisPoint.extend F K _ t)
      (basePoints F K G x)).mpr (by rwa [MulEquiv.symm_apply_apply])
    rw [affinePointsTarget_galoisExtend] at h1
    have h2 := (mem_range_iff_basePoints i (basePoints F K G x)).mp (hcent _ h1)
    rwa [MulEquiv.symm_apply_apply] at h2
  have hα' : α ∈ Set.range P.root := by
    rw [hP.2.1]
    exact (mem_rootFinset (roots_baseChange_finite hG i hTK)).mp hα
  obtain ⟨a, rfl⟩ := hα'
  have h := characterValue_root_ne_one _
    (fun s s' h => EquivariantCharacterValueDescent.eq_of_characterValue_eq hTK h)
    P hP.2.2 _ hcentK a
  rw [characterValue_basePoints_symm_extend] at h
  exact fun h' => h (Units.val_eq_one.mp h')

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [CharZero F]
  [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
  (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
  (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
  (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
  (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
  (v : AbsoluteValue F ℝ)

/-- Strong regularity makes `Δ_II` and the powered discriminant term `Δ_IV` nonzero.
The other two terms of `deltaQuasiSplitPart` are units. -/
theorem deltaQuasiSplitPart_ne_zero {γH : affinePoints H (CommAlgCat.of F F)}
    {γG : affinePoints G (CommAlgCat.of F F)} {c : QuasiSplitChoice F K L G H}
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hreg : IsStronglyRegularPoint F K γG)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c) :
    deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c ≠ 0 := by
  have hcent := Weil.choiceCentralizerLeTorus.{u} F K W L aL D q G H a₀ dsc dG dH ℓ
    pair art jH s₀ sH hd γH γG c hreg hc
  have hcentH := Weil.endoscopicCentralizerLeTorus.{u} F K W L aL D q G H a₀ dsc dG dH ℓ
    pair art jH s₀ sH hd γH γG c hreg hc
  obtain ⟨hH, eH, he, -⟩ := hc.dualTorus_eq
  have hiH := conjugatingIsoMaximalTorus.{u} F K H hd.reductiveH dH c.torusH c.inclusionH hH eH he
  have hTK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (k := F) (E := K) c.torus c.isMaximal.1
  have hTHK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (k := F) (E := K) c.torusH hiH.1
  have hroot := root_ne_one (K := K) hd.reductive c.isMaximal c.image (by
    intro g hg
    rw [← affinePointsTarget_galoisExtend] at hg
    exact hcent g hg)
  have hrootH := root_ne_one (K := K) hd.reductiveH hiH c.point (by rw [hc.point]; exact hcentH)
  have hII : deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point ≠ 0 :=
    deltaII_ne_zero _ _ (isRationalPoint_pointValues F K c.torus _) hroot
  have hIV : deltaIVOf K v c.inclusion c.inclusionH c.embedding c.point ≠ 0 :=
    div_ne_zero
      (weylDiscriminant_ne_zero v (rootFinset_isGaloisRootSet hd.reductive c.isMaximal hTK)
        (isRationalPoint_pointValues F K c.torus _) hroot)
      (weylDiscriminant_ne_zero v (rootFinset_isGaloisRootSet hd.reductiveH hiH hTHK)
        (isRationalPoint_pointValues F K c.torusH _) hrootH)
  unfold deltaQuasiSplitPart
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Units.ne_zero _) hII) (Units.ne_zero _))
    (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hIV))

end Langlands.Endoscopy.TransferFactor.Arch
