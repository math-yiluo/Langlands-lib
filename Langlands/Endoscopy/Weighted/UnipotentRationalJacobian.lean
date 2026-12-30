import Langlands.Endoscopy.Weighted.UnipotentRationalDisplacement
import Langlands.Endoscopy.Weighted.RadicalDeterminant
import Langlands.Endoscopy.Weighted.UnipotentPushforwardMeasure

/-! # The Jacobian of `u ↦ Ad(u⁻¹) Z - Z` up to a volume identity

Let `G` be a connected reductive group over a nonarchimedean local field `F`, `ν` a cocharacter,
`l : L → G` and `u : U → G` representatives of `Z_G(ν)` and of `U_G(ν)`, and `𝔲` the Lie algebra
of `U_G(ν)`. Homogeneous polynomial coordinates `y` of positive degrees on `U_G(ν)` give a chart
`radicalChart ν u hu hy : U(F) → 𝔲`, reading the `y`-coordinates of a point as the linear
coordinates of `𝔲` attached to `y`.

For a Haar measure `du` on `U(F)` with `du(K) = 1` and an additive Haar measure `dN` on `𝔲`
giving the chart image of `K` mass one, the map `b ↦ Ad(u(b)⁻¹) Z - Z`, `Z = l(m⁻¹ • z)`, pushes
`du` to `|D_L(z)|^{1/2} / |D_G(l z)|^{1/2}` times `dN` whenever the centralizer of `l z` is a
maximal torus (`lintegral_displacement_eq`). The volume hypothesis is the only input that depends
on the normalizing set `K`. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.PointTopology

universe u

namespace Langlands.Endoscopy.Weighted.RationalDisplacement

open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie ENNReal
open GroupScheme GroupScheme.Corepresented GroupScheme.Corepresented.UnipotentPrimitive
open GroupScheme.Dynamic.GradedCoordinates GroupScheme.Dynamic.RationalCoordinates
open MeasureTheory UnipotentPushforward

attribute [local instance] Langlands.Endoscopy.Weighted.lieSpaceTop
  Langlands.Endoscopy.Weighted.lieSpaceMeasurable

section Chart

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom]

/-- **The coordinate chart of the radical.** For a representative `u : U → G` of `U_G(ν)` and
polynomial coordinates `y` on `U_G(ν)`, the point `b ∈ U(F)` goes to the vector of `𝔲` whose
linear coordinates attached to `y` are the `y`-coordinates of `u(b)`. -/
def radicalChart {U : GroupScheme (Spec (CommRingCat.of F))} (u : U ⟶ G)
    (hu : (Dynamic.unipotent ν).IsRepresentedBy u) {n : ℕ} {y : Fin n → coordAlgebra G ν}
    (hy : Function.Bijective (MvPolynomial.aeval y :
      MvPolynomial (Fin n) (CommRingCat.of F) →ₐ[CommRingCat.of F] coordAlgebra G ν))
    (b : rationalPoints U) : radical ν :=
  unipotentLieEquiv G ν hy (pointEquiv G ν hy (hu.pointsEquiv _ b))

end Chart

section Jacobian

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

set_option maxHeartbeats 1600000 in
/-- **The Jacobian of the displacement, given the volume identity.** Let `G` be connected
reductive over `F`, `l : L → G` a representative of `Z_G(ν)` and `u : U → G` one of `U_G(ν)`.
Let `z` be a vector of the Lie algebra of `L` such that the centralizer of `l z` is represented
by a maximal torus, and `m ∈ L(F)`. Let `du` be a Haar measure on `U(F)` with `du(K) = 1`, and
`dN` an additive Haar measure on `𝔲` giving the image of `K` under some chart `radicalChart`
mass one. Then for `Z = l(m⁻¹ • z)` and every measurable `φ` on `𝔤`,
`∫ φ(Ad(u(b)⁻¹) Z - Z) db = |D_L(z)|^{1/2} / |D_G(l z)|^{1/2} · ∫ φ dN`. -/
theorem lintegral_displacement_eq {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [Smooth G.X.hom] (hG : IsConnectedReductive G)
    (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom]
    {L : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom L.X.hom] (l : L ⟶ G)
    (hl : (Dynamic.centralizer ν).IsRepresentedBy l)
    {U : GroupScheme (Spec (CommRingCat.of F))} [IsAffine U.X.left]
    [LocallyOfFiniteType U.X.hom] (u : U ⟶ G) (hu : (Dynamic.unipotent ν).IsRepresentedBy u)
    (z : RationalLie.Space L)
    (ht : ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G),
      IsMaximalTorus j ∧
        (Lie.elementCentralizer G (Lie.targetMapLinear l F z).toMul).IsRepresentedBy j)
    (m : rationalPoints L) :
    letI : TopologicalSpace (rationalPoints U) := rationalPointTopology F U.X
    letI : MeasurableSpace (rationalPoints U) := borel _
    ∀ (K : Set (rationalPoints U)) (du : Measure (rationalPoints U)) [du.IsHaarMeasure],
      du K = 1 →
    ∀ (dN : Measure (radical ν)) [dN.IsAddHaarMeasure],
      (∃ (n : ℕ) (d : Fin n → ℕ) (y : Fin n → coordAlgebra G ν), (∀ j, 0 < d j) ∧
        (∀ j, y j ∈ CommutativeAlgebra.GradedLine.homog
          (isGrading_unipCoaction (Dynamic.Affine.cocharacter ν)) (d j)) ∧
        ∃ hy : Function.Bijective (MvPolynomial.aeval y :
            MvPolynomial (Fin n) (CommRingCat.of F) →ₐ[CommRingCat.of F] coordAlgebra G ν),
          dN (radicalChart ν u hu hy '' K) = 1) →
    ∀ φ : RationalLie.Space G → ℝ≥0∞, Measurable φ →
      ∫⁻ b, φ ((rationalPoints.map u b)⁻¹ • Lie.targetMapLinear l F (m⁻¹ • z) -
          Lie.targetMapLinear l F (m⁻¹ • z)) ∂du =
        ENNReal.ofReal (lieDiscriminantFactor F z /
          lieDiscriminantFactor F (Lie.targetMapLinear l F z)) * ∫⁻ n, φ n.val ∂dN := by
  let : TopologicalSpace (rationalPoints U) := rationalPointTopology F U.X
  let : MeasurableSpace (rationalPoints U) := borel _
  intro K du _ hdu dN _ hvol φ hφ
  obtain ⟨n, d, y, hd, hhom, hy, hK⟩ := hvol
  have : LocallyOfFiniteType G.X.hom := inferInstance
  -- topological and measurable structures
  have : IsTopologicalGroup (rationalPoints U) := rationalPoint_isTopologicalGroup F U
  have : BorelSpace (rationalPoints U) := ⟨rfl⟩
  have : BorelSpace (RationalLie.Space G) := ⟨rfl⟩
  have : IsModuleTopology F (RationalLie.Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (RationalLie.Space G) :=
    IsModuleTopology.isTopologicalAddGroup F (RationalLie.Space G)
  have : SecondCountableTopology F :=
    Langlands.HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  let : MeasurableSpace (Fin n → F) := borel _
  have : BorelSpace (Fin n → F) := ⟨rfl⟩
  -- the vector `Z` and the determinant factor
  let Z := Lie.targetMapLinear l F (m⁻¹ • z)
  have hZ : Z ∈ (Dynamic.centralizer ν).lie F := by
    rw [SubgroupFunctor.lie_eq_range _ F l hl]
    exact LinearMap.mem_range_self _ _
  have hu' : ∀ N ∈ radical ν, LieAlgebra.ad F _ Z N ∈ radical ν :=
    RadicalDeterminant.ad_mem_radical ν l hl (m⁻¹ • z)
  obtain ⟨hdet, hratio⟩ := RadicalDeterminant.ofReal_inv_det_smul_eq hG ν l hl z ht m⁻¹ hu'
  -- the charts
  let φU := rationalPointSubgroupHomeomorph F (Dynamic.unipotent ν) u hu
    (Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_unipotent ν hu)
  let E : (Fin n → F) ≃ₜ rationalPoints U :=
    (subgroupCoordinates G ν hy).trans φU.toHomeomorph.symm
  let ℓ : (Fin n → F) ≃L[F] radical ν := continuousEquivOfSubmodule (radical ν)
    (unipotentLieEquiv G ν hy)
  have hm : ∀ b : rationalPoints U, (rationalPoints.map u b)⁻¹ • Z - Z ∈ radical ν :=
    fun b => smul_sub_mem_radical hZ hy hd hhom (φU b)
  let N : rationalPoints U → radical ν := fun b => ⟨_, hm b⟩
  have hφE : ∀ v, φU (E v) = subgroupCoordinates G ν hy v := fun v =>
    φU.apply_symm_apply _
  have hsymm' : ∀ b, ℓ.symm (N b) = commVector hZ y (φU b) := fun b =>
    unipotentLieEquiv_symm_smul_sub hZ hy hd hhom (φU b) (hm b)
  have hsymm : ∀ v, ℓ.symm (N (E v)) = commVector hZ y (subgroupCoordinates G ν hy v) :=
    fun v => (hsymm' (E v)).trans (congrArg _ (hφE v))
  have hNc : Continuous N := by
    have h : N = fun b => ℓ (ℓ.symm (N (E (E.symm b)))) := by
      funext b
      simp
    rw [h]
    simp only [hsymm]
    exact ℓ.continuous.comp ((continuous_commVector hZ hy).comp E.symm.continuous)
  -- the image of `K` under the chart
  have hchart : radicalChart ν u hu hy '' K = ℓ '' (E ⁻¹' K) := by
    rw [← E.image_symm, Set.image_image]
    rfl
  rw [hchart] at hK
  have h := lintegral_comp_eq_of_chart unipotentBijection (V := Fin n → F) (coordFiltration F d)
    (Finset.univ.sup d) ?_ ?_ ?_ E ?_ ℓ N hNc.measurable ((LieAlgebra.ad F _ Z).restrict hu')
    ?_ hdet ?_ K (ℓ '' (E ⁻¹' K)) (Set.preimage_image_eq _ ℓ.injective).symm du hdu dN hK
    (fun x => φ x) (hφ.comp measurable_subtype_coe)
  · exact h.trans (congrArg (· * ∫⁻ x, φ x.val ∂dN) hratio)
  · ext v
    simp only [Submodule.mem_top, iff_true, mem_coordFiltration]
    intro j hj
    exact absurd hj (Nat.not_le.2 (hd j))
  · ext v
    simp only [Submodule.mem_bot, mem_coordFiltration]
    refine ⟨fun hv => funext fun j => hv j (Finset.le_sup (Finset.mem_univ j)), ?_⟩
    rintro rfl j _
    rfl
  · intro i i' hii' v hv j hj
    exact hv j (hj.trans hii')
  · intro g i v w hw k hk
    simp only [Pi.sub_apply]
    have h : E.symm (g * E (v + w)) k = E.symm (g * E v) k + w k :=
      symm_mul_apply_add_of_mulEquiv hy d hhom hd
        ((subgroupMulEquiv G ν).trans φU.symm.toMulEquiv) E.toEquiv
        (fun b j => subgroupCoordinates_symm_apply G ν hy (φU b) j) g v w i hw k hk
    rw [h]
    ring
  · intro i w hw k hk
    exact unipotentLieEquiv_symm_ad_eq_zero hZ hy hd hhom hu' w i hw k hk
  · intro i v w hw k hk
    simp only [Pi.sub_apply]
    have h : ℓ.symm (N (E (v + w))) k = ℓ.symm (N (E v)) k +
        ℓ.symm ((LieAlgebra.ad F _ Z).restrict hu' (ℓ w)) k := by
      rw [hsymm, hsymm]
      exact commVector_add hZ hy hd hhom hu' v w i hw k hk
    rw [h]
    ring

end Jacobian

end Langlands.Endoscopy.Weighted.RationalDisplacement
