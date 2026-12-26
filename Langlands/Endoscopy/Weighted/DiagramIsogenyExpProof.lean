import Langlands.Endoscopy.Weighted.DiagramIsogenyExp
import Langlands.Endoscopy.Weighted.DiagramGeometricExpProof
import Langlands.Endoscopy.Weighted.DiagramToralExpProof
import Langlands.Endoscopy.Weighted.LocalExponentialProof
import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof
import Langlands.Endoscopy.Weighted.ToralChartVector
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardProof
import Langlands.GroupScheme.Reductive.AlgebraicExtensionAscent
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.Ngo.Hitchin.NormLifting

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology
open scoped GeometricLie

namespace DiagramIsogenyExp
open GaloisPointComparison

/-- Over the separable closure, two maximal tori of a connected reductive group are conjugate. -/
theorem exists_conjugatesTori {F : Type} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {R T : CommGroupScheme (Spec (CommRingCat.of F))}
    (j : R.toGrp ⟶ G) (i : T.toGrp ⟶ G) (hG : IsConnectedReductive G)
    (hj : IsMaximalTorus j) (hi : IsMaximalTorus i) :
    ∃ h c, GeometricLie.ConjugatesTori (SeparableClosure F) j i h c := by
  let K := SeparableClosure F
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : Smooth G.X.hom := hG.smooth
  have hK := hG.baseChange_of_algebraicExtension (K := K)
  have : Smooth (baseChanged F K G).X.hom := hK.smooth
  have : IsAffineHom (baseChanged F K G).X.hom := hK.isAffineHom
  have : ConnectedSpace (baseChanged F K G).X.left := hK.connectedSpace
  have hj' := maximalTorusBaseChangeForward F K G R j hj
  have hi' := maximalTorusBaseChangeForward F K G T i hi
  obtain ⟨g, φ, hg⟩ := maximalTorusConjugacy K (baseChanged F K G) _ _ _ _ hj' hi'
  let h : GeometricLie.Points K G :=
    Lie.affineBaseChangeEquiv F K G K (AffineWeil.sectionsCoeffEquiv K _ g)
  have hh : GeometricLie.sectionOver K h = g := by
    change (AffineWeil.sectionsCoeffEquiv K _).symm ((Lie.affineBaseChangeEquiv F K G K).symm
      (Lie.affineBaseChangeEquiv F K G K (AffineWeil.sectionsCoeffEquiv K _ g))) = g
    simp only [MulEquiv.symm_apply_apply]
  refine ⟨h, φ, ?_⟩
  unfold GeometricLie.ConjugatesTori
  rw [hh]
  exact hg.symm

/-- An integer prime to the residue characteristic is a unit of the valuation ring. -/
theorem norm_natCast_eq_one {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (residueChar F).Coprime n) :
    letI := LocalGalois.localNormedField F
    ‖(n : F)‖ = 1 := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one F n) (not_lt.mp fun hlt => ?_)
  have hd := (LocalExp.norm_nat_lt_one (LocalExp.residue_norm_lt_one F) n).mpr hlt
  exact (Nat.Prime.coprime_iff_not_dvd (residueChar_prime F)).mp hn hd

/-- Scaling by the inverse of an integer prime to the residue characteristic preserves
topological nilpotence. -/
theorem isTopNilpotent_inv_smul {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {X : Additive (lieKernel G F)} (hX : IsTopNilpotent G X) {n : ℕ}
    (hn : (residueChar F).Coprime n) :
    IsTopNilpotent G ((n : F)⁻¹ • X) := by
  let := LocalGalois.localNormedField F
  have hc : ‖(n : F)⁻¹‖ = 1 := by rw [norm_inv, norm_natCast_eq_one hn, inv_one]
  intro m ρ
  have hA := hX m ρ
  rw [map_smul]
  simp only [smul_pow]
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  have hab := tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA a) b)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow, hc, one_pow, one_mul]
    using hab

/-- `twistRationalMap` is natural for morphisms of group schemes. -/
theorem twistRationalMap_map {F : Type} [Field F] {G G' : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ G') (x : rationalPoints G) :
    twistRationalMap F G' (rationalPoints.map f x) =
      G.affinePointsTarget f (CommAlgCat.of F (SeparableClosure F)) (twistRationalMap F G x) := by
  change GaloisPoint.extend F (SeparableClosure F) G'
    (rationalCoeffEquiv F G' (rationalPoints.map f x)) = _
  rw [rationalCoeffEquiv_map]
  exact DFunLike.congr_fun (G.affinePointsTarget_naturality f
    (CommAlgCat.ofHom (Algebra.ofId F (SeparableClosure F)))) _

/-- Extending a rational Lie vector commutes with the differential of a morphism. -/
theorem extend_targetMapLinear {F : Type} [Field F] {H G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] (f : H ⟶ G) (Y : Additive (lieKernel H F)) :
    (GeometricLie.extend (SeparableClosure F) G (Lie.targetMapLinear f F Y)).val =
      Lie.targetMapLinear f (SeparableClosure F)
        (GeometricLie.extend (SeparableClosure F) H Y).val :=
  (lieKernelHomLinear_map f (Algebra.ofId F (SeparableClosure F)) Y).symm

/-- The differential of a composite is the composite of the differentials. -/
theorem targetMapLinear_comp_apply {F : Type} [Field F]
    {H₁ H₂ H₃ : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H₁.X.hom] [IsAffineHom H₂.X.hom] [IsAffineHom H₃.X.hom]
    (u : H₁ ⟶ H₂) (v : H₂ ⟶ H₃) (A : Type) [CommRing A] [Algebra F A]
    (X : Additive (lieKernel H₁ A)) :
    Lie.targetMapLinear (u ≫ v) A X = Lie.targetMapLinear v A (Lie.targetMapLinear u A X) :=
  congrArg Additive.ofMul (Subtype.ext (Category.assoc _ _ _).symm)

/-- The differential of multiplication by `n` on a commutative group is multiplication
by `n`. -/
theorem targetMapLinear_nsmul {F : Type} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.toGrp.X.hom] (A : Type) [CommRing A] [Algebra F A] (n : ℕ)
    (X : Additive (lieKernel T.toGrp A)) :
    Lie.targetMapLinear (CommGroupScheme.groupHom (n • 𝟙 T)) A X = n • X := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact Ngo.Hitchin.NormLifting.comp_nsmul_id X.toMul.val n

/-- A torus isomorphism realizing a geometric conjugation carries every extended rational
Lie vector of the source torus to a Lie vector of the target torus. -/
theorem exists_toralVector {F : Type} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {R T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom R.toGrp.X.hom] [IsAffineHom T.toGrp.X.hom]
    {j : R.toGrp ⟶ G} {i : T.toGrp ⟶ G} {h : GeometricLie.Points (SeparableClosure F) G}
    {c : (CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj R ≅
      (CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj T}
    (hc : GeometricLie.ConjugatesTori (SeparableClosure F) j i h c)
    (Y : Additive (lieKernel R.toGrp F)) :
    ∃ X, h • (GeometricLie.extend (SeparableClosure F) G (Lie.targetMapLinear j F Y)).val =
      Lie.targetMapLinear i (SeparableClosure F) X := by
  let z := (Lie.kernelBaseChangeEquiv F (SeparableClosure F) R.toGrp (SeparableClosure F)).symm
    (GeometricLie.extend (SeparableClosure F) R.toGrp Y).val.toMul
  refine ⟨Additive.ofMul (Lie.kernelBaseChangeEquiv F _ T.toGrp _
    (Lie.targetMap (CommGroupScheme.groupHom c.hom) _ z)), ?_⟩
  have ht := hc.tangent z
  rw [MulEquiv.apply_symm_apply] at ht
  rw [extend_targetMapLinear]
  exact ht

/-- Scaling the rational Lie vector by `1 / n` scales the toral Lie vector by `1 / n`. -/
theorem smul_extend_inv {F : Type} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {R T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom R.toGrp.X.hom] [IsAffineHom T.toGrp.X.hom]
    {j : R.toGrp ⟶ G} {i : T.toGrp ⟶ G} (h : GeometricLie.Points (SeparableClosure F) G)
    {Y : Additive (lieKernel R.toGrp F)} {X : Additive (lieKernel T.toGrp (SeparableClosure F))}
    (hX : h • (GeometricLie.extend (SeparableClosure F) G (Lie.targetMapLinear j F Y)).val =
      Lie.targetMapLinear i (SeparableClosure F) X) (n : ℕ) :
    h • (GeometricLie.extend (SeparableClosure F) G
        (Lie.targetMapLinear j F ((n : F)⁻¹ • Y))).val =
      Lie.targetMapLinear i (SeparableClosure F) ((n : SeparableClosure F)⁻¹ • X) := by
  rw [map_smul, map_smul, ← hX]
  change GroupScheme.adjoint G (SeparableClosure F) h
      (lieKernelMapLinear G (Algebra.ofId F (SeparableClosure F))
        ((n : F)⁻¹ • Lie.targetMapLinear j F Y)) =
    (n : SeparableClosure F)⁻¹ • GroupScheme.adjoint G (SeparableClosure F) h
      (lieKernelMapLinear G (Algebra.ofId F (SeparableClosure F)) (Lie.targetMapLinear j F Y))
  rw [map_smulₛₗ, map_smul]
  congr 1
  simp

/-- Lifting a toral Lie vector through the isogeny `q` with `r ≫ q = n`. -/
theorem isogeny_lift {F : Type} [Field F] [CharZero F]
    {T W : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.toGrp.X.hom] [IsAffineHom W.toGrp.X.hom]
    (q : W.toGrp ⟶ T.toGrp) (r : T.toGrp ⟶ W.toGrp) {n : ℕ} (hn : 0 < n)
    (hrq : r ≫ q = CommGroupScheme.groupHom (n • 𝟙 T))
    (X : Additive (lieKernel T.toGrp (SeparableClosure F))) :
    Lie.targetMapLinear q (SeparableClosure F)
        (Lie.targetMapLinear r (SeparableClosure F) ((n : SeparableClosure F)⁻¹ • X)) = X ∧
      (n : SeparableClosure F) • Lie.targetMapLinear r (SeparableClosure F)
        ((n : SeparableClosure F)⁻¹ • X) = Lie.targetMapLinear r (SeparableClosure F) X := by
  have hn0 : (n : SeparableClosure F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨?_, by rw [map_smul, smul_inv_smul₀ hn0]⟩
  rw [← targetMapLinear_comp_apply, hrq, targetMapLinear_nsmul,
    ← Nat.cast_smul_eq_nsmul (SeparableClosure F), smul_inv_smul₀ hn0]

/-- A rational exponential pair of the torus `R`, carried to `G` and conjugated by a
geometric element taking its Lie vector into the torus `T`, lies on the geometric
exponential graph of `T`, with a single scalar exponential on character differentials. -/
theorem toral_transport (hgeo : DiagramGeometricExpStatement.{0})
    (htor : DiagramToralExpStatement)
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {R T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom R.toGrp.X.hom] [IsAffineHom T.toGrp.X.hom]
    (j : R.toGrp ⟶ G) (i : T.toGrp ⟶ G) (hG : IsConnectedReductive G)
    (hj : IsMaximalTorus j) (hi : IsMaximalTorus i) (hbound : WaldspurgerGroupBound F R.toGrp)
    {Y : Additive (lieKernel R.toGrp F)} {u : rationalPoints R.toGrp}
    (hY : IsTopNilpotent R.toGrp Y) (hu : IsLieExponential R.toGrp Y u)
    (h : GeometricLie.Points (SeparableClosure F) G)
    {X : Additive (lieKernel T.toGrp (SeparableClosure F))}
    (hX : h • (GeometricLie.extend (SeparableClosure F) G (Lie.targetMapLinear j F Y)).val =
      Lie.targetMapLinear i (SeparableClosure F) X) :
    ∃ t, MulAut.conj h (twistRationalMap F G (rationalPoints.map j u)) =
        affinePointsTarget T.toGrp i (CommAlgCat.of F (SeparableClosure F)) t ∧
      DiagramExpPair T.toGrp X t ∧
      ∃ f : SeparableClosure F → SeparableClosure F, f 0 = 1 ∧ ∀ χ,
        ((diagramGeometricValue (SeparableClosure F) T t χ).toMul : SeparableClosure F) =
          f (diagramGeometricDifferential (SeparableClosure F) T χ X) := by
  have hR : IsConnectedReductive R.toGrp := hj.1.isConnectedReductive_of_fieldSplitting
  have : Smooth G.X.hom := hG.smooth
  have : Smooth R.toGrp.X.hom := hR.smooth
  have hpair := (((hgeo R.toGrp inferInstance).2.2 hR hbound).1 Y u).mpr ⟨hY, hu⟩
  have hpG := (hgeo G inferInstance).2.1 R.toGrp j _ _ hpair
  rw [← extend_targetMapLinear, ← twistRationalMap_map] at hpG
  obtain ⟨E⟩ := (hgeo G inferInstance).1
  obtain ⟨hdom, hexp⟩ := (E.graph _ _).mp hpG
  have hconj : DiagramExpPair G
      (h • (GeometricLie.extend (SeparableClosure F) G (Lie.targetMapLinear j F Y)).val)
      (h * twistRationalMap F G (rationalPoints.map j u) * h⁻¹) :=
    (E.graph _ _).mpr ⟨E.stable h _ hdom, by rw [E.conjugate h _ hdom, hexp]⟩
  rw [hX] at hconj
  obtain ⟨t, ht, htp, f, hf0, hf⟩ := htor i hG hi X _ hconj
  exact ⟨t, by rw [MulAut.conj_apply, ht], htp, f, hf0, fun χ => (hf χ).2⟩

end DiagramIsogenyExp

open DiagramIsogenyExp

set_option maxHeartbeats 1000000 in
/-- The isogeny transport of exponentials follows from the geometric exponential graph
and its restriction to maximal tori. -/
theorem diagramIsogenyExp_of (hgeo : DiagramGeometricExpStatement.{0})
    (htor : DiagramToralExpStatement) : DiagramIsogenyExpStatement := by
  intro F _ _ _ _ _ G _ R T W _ _ _ j i q r n hG hj hi hW hn hcop hrq hbound
  dsimp only
  have hR : IsConnectedReductive R.toGrp := hj.1.isConnectedReductive_of_fieldSplitting
  refine ⟨exists_conjugatesTori j i hG hj hi, fun u hu => ?_⟩
  obtain ⟨Y, ⟨hYn, hYe⟩, -⟩ := (localExponential F R.toGrp hR hbound).2 u hu
  obtain ⟨hnat, hexp, -⟩ := (exponentialNaturality F G).1 R.toGrp j
  refine ⟨Y, hYn, hYe, hnat Y hYn, hexp Y u hYe, fun h c hc => ?_⟩
  obtain ⟨X, hX⟩ := exists_toralVector hc Y
  have hY'n := isTopNilpotent_inv_smul hYn hcop
  obtain ⟨u', hu'e⟩ := ((localExponential F R.toGrp hR hbound).1 _ hY'n).1.exists
  have htt := toral_transport (F := F) (G := G) (R := R) (T := T)
    hgeo htor j i hG hj hi hbound (Y := Y) (u := u) hYn hYe h (X := X) hX
  obtain ⟨t, ht, hpair, f, hf0, hf⟩ := htt
  have hX' := smul_extend_inv h hX n
  have hu' : IsLieExponential R.toGrp ((n : F)⁻¹ • Y) u' := by
    convert hu'e using 0
  have h2 := toral_transport (F := F) (G := G) (R := R) (T := T)
    hgeo htor j i hG hj hi hbound (Y := (n : F)⁻¹ • Y) (u := u') hY'n hu' h
    (X := (n : SeparableClosure F)⁻¹ • X)
  have h4 := h2 (by convert hX' using 0)
  obtain ⟨t', -, hpair', -⟩ := h4
  have hT : IsConnectedReductive T.toGrp := hi.1.isConnectedReductive_of_fieldSplitting
  have hWr : IsConnectedReductive W.toGrp := hW.isConnectedReductive_of_fieldSplitting
  have : Smooth T.toGrp.X.hom := hT.smooth
  have : Smooth W.toGrp.X.hom := hWr.smooth
  have hpW := (hgeo W.toGrp inferInstance).2.1 T.toGrp r _ _ hpair'
  obtain ⟨hqZ', hnZ'⟩ := isogeny_lift q r hn hrq X
  have hqZ : Lie.targetMapLinear q (SeparableClosure F)
      (Lie.targetMapLinear r (SeparableClosure F) ((n : SeparableClosure F)⁻¹ • X)) = X := by
    convert hqZ' using 0
  have hpT := (hgeo T.toGrp inferInstance).2.1 W.toGrp q _ _ hpW
  rw [hqZ] at hpT
  have hE := (hgeo T.toGrp inferInstance).1
  obtain ⟨E⟩ := hE
  have ha := ((E.graph _ _).mp hpT).2.symm.trans ((E.graph _ _).mp hpair).2
  refine ⟨X, t, hX, ht, hpair, ⟨f, hf0, hf⟩, ?_⟩
  exact ⟨_, _, hqZ, hnZ', ha, hpW⟩

/-- Exponentials transport through the inverse diagram differential of an isogeny of
maximal tori whose composite is multiplication by an integer prime to the residue
characteristic. -/
theorem diagramIsogenyExp : DiagramIsogenyExpStatement :=
  diagramIsogenyExp_of diagramGeometricExp diagramToralExp

end Langlands.Endoscopy.Weighted
