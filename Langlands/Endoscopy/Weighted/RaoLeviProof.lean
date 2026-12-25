import Langlands.Endoscopy.Weighted.RaoLevi
import Langlands.Endoscopy.Weighted.RaoExponentialProof
import Langlands.Endoscopy.Weighted.RadicalChangeProof
import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof
import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof

/-! # The unipotent orbit chart in a twisted Levi: proof -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Endoscopy.SimultaneousTransfer
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie Matrix
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified

universe t u v w z

open Dynamic.GradedCoordinates in
/-- The differential on the represented unipotent group agrees, under its
inclusion, with the rational adjoint action on the ambient Lie algebra. -/
private theorem differential_inclusion' {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
    {Z U : GroupScheme (Spec (CommRingCat.of k))} {iZ : Z ⟶ G} {iU : U ⟶ G}
    (hZ : (Dynamic.centralizer χ).IsRepresentedBy iZ)
    (hU : (Dynamic.unipotent χ).IsRepresentedBy iU)
    [IsAffineHom U.X.hom] (m : rationalPoints Z) (v : RationalLie.Space U) :
    Lie.targetMapLinear iU k ((Dynamic.centralizerAdjointAction hZ hU).differential
      (toBase (baseTest k) ≫ m) v) =
        (m ≫ iZ.hom.hom : rationalPoints G) • Lie.targetMapLinear iU k v := by
  apply Additive.toMul.injective
  apply Subtype.ext
  have hm : Lie.constant Z (toBase (baseTest k) ≫ m) ≫ iZ.hom.hom =
      Lie.constant G (AffineWeil.sectionsCoeffEquiv k G (m ≫ iZ.hom.hom)) := by
    have hbase : AffineWeil.sectionsCoeffEquiv k G (m ≫ iZ.hom.hom) =
        toBase (baseTest k) ≫ m ≫ iZ.hom.hom := by
      rw [← rationalPointEquiv_eq_toBase]
      apply Over.OverMorphism.ext
      rw [AffineWeil.sectionsCoeffEquiv_left, rationalPointEquiv_left]
    rw [hbase]
    exact Category.assoc _ _ _
  change (Dynamic.centralizerAdjointAction hZ hU).act (Lie.constant Z (toBase (baseTest k) ≫ m))
    v.toMul.val ≫ iU.hom.hom = (adjoint G k (AffineWeil.sectionsCoeffEquiv k G (m ≫ iZ.hom.hom))
      (Lie.targetMapLinear iU k v)).toMul.val
  rw [Dynamic.centralizerAdjointAction_act_comp, hm, adjoint_val]
  rfl

/-- Rational Levi points preserve the image of the Lie algebra of the
unipotent radical. -/
theorem smul_mem_radicalSpace {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    [IsAffineHom (Dynamic.Affine.unipotentScheme χ).X.hom]
    {g : rationalPoints G} (hg : g ∈ RationalPoint.levi χ) {v : RationalLie.Space G}
    (hv : v ∈ radicalSpace χ) : g • v ∈ radicalSpace χ := by
  have hZ := Dynamic.Affine.isRepresentedBy_centralizerHom χ
  have hU := Dynamic.Affine.isRepresentedBy_unipotentHom χ
  have hz : g ∈ (SubgroupFunctor.range (Dynamic.Affine.centralizerHom χ)).carrier
      (Over.mk (𝟙 _)) := by
    rw [hZ.2]
    exact hg
  obtain ⟨m, hm⟩ := SubgroupFunctor.mem_range.mp hz
  obtain ⟨w, rfl⟩ := hv
  rw [← hm, ← differential_inclusion' hZ hU m w]
  exact ⟨_, rfl⟩

/-- In the finite Lie coordinates, the iterates of `y ↦ g • y - y` are the
powers of the adjoint matrix of `g` minus one. -/
theorem coord_iterate_smul_sub {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (g : rationalPoints G) (y : RationalLie.Space G) (m : ℕ) :
    Lie.coordinateEquiv (Lie.finiteCoordinates G) k ((fun y => g • y - y)^[m] y) =
      (((Lie.adjointRepresentation (Lie.finiteCoordinates G)).rationalMatrix g :
        Matrix _ _ k) - 1) ^ m *ᵥ Lie.coordinateEquiv (Lie.finiteCoordinates G) k y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', map_sub, LieKernel.OrbitMeasuresProof.coord_smul, ih,
      pow_succ', ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- A Levi point commuting with the torus parameter, whose inverse has a
unipotent adjoint matrix, satisfies the compatibility condition. -/
theorem RadicalOrbit.compatible_of_isNilpotent {F : Type t} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {I : Type} [Fintype I]
    {S : Finset (I → ℤ)} (R : RadicalOrbit F S) (ξ : RationalPoint.levi R.χ)
    (hc : ∀ b, Commute (R.a b) ξ)
    (hn : IsNilpotent (((Lie.adjointRepresentation (Lie.finiteCoordinates R.G)).rationalMatrix
      (ξ : rationalPoints R.G)⁻¹ : Matrix (Fin (Module.finrank F (RationalLie.Space R.G)))
        (Fin (Module.finrank F (RationalLie.Space R.G))) F) - 1)) : R.Compatible ξ := by
  set g : rationalPoints R.G := (ξ : rationalPoints R.G)⁻¹
  have hg : g ∈ RationalPoint.levi R.χ := (RationalPoint.levi R.χ).inv_mem ξ.2
  let T : RationalLie.Space R.G →ₗ[F] RationalLie.Space R.G :=
    (RationalLie.conjugation R.G g).toLinearEquiv.toLinearMap
  let U : Module.End F (radicalSpace R.χ) :=
    T.restrict fun v hv => smul_mem_radicalSpace R.χ hg hv
  refine ⟨hc, U, ?_, fun v => rfl⟩
  obtain ⟨m, hm⟩ := hn
  refine ⟨m, LinearMap.ext fun v => Subtype.ext ?_⟩
  have key : ∀ r : ℕ, (((U - 1) ^ r) v : RationalLie.Space R.G) =
      (fun y => g • y - y)^[r] (v : RationalLie.Space R.G) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih]
      rfl
  rw [key, LinearMap.zero_apply, ZeroMemClass.coe_zero]
  apply (Lie.coordinateEquiv (Lie.finiteCoordinates R.G) F).injective
  rw [coord_iterate_smul_sub, hm, Matrix.zero_mulVec, map_zero]

attribute [local instance] radicalTop radicalMeasurable

/-- The orbit chart in a twisted Levi from the exponential on positive
weight spaces. -/
theorem raoLeviStatement_of_exponential (hexp : RaoExponentialStatement.{t}) :
    RaoLeviStatement.{t,u,v,w,z} := by
  intro F _ _ _ _ _ I _ S R _ G₀ _ _ _ χ α _ i hi hrange k hk hcomm G _ _ _ _ _ _ _ X _ M _ _ _
    Y _ B C P f j o hj hPi ho hU
  have : T2Space F := Langlands.HarmonicAnalysis.GeneralLocalField.t2Space F
  have : LocallyCompactSpace (rationalPoints R.G) := rationalPoint_locallyCompactSpace F R.G
  have : SecondCountableTopology (rationalPoints R.G) :=
    rationalPoint_secondCountableTopology F R.G
  have : BorelSpace (rationalPoints R.G) := ⟨rfl⟩
  have : LocallyCompactSpace (RationalPoint.unipotent R.χ) :=
    (BruhatTits.DynamicUnipotentContainment.isClosed_unipotentPoints R.χ).locallyCompactSpace
  obtain ⟨E, hEc, hEg, -, hEinv, -, -, -, hEmat⟩ := hexp χ i hi hrange
  -- The radical isomorphism and its measure.
  let s₀ : RationalPoint.unipotent R.χ ≃* P.U :=
    ((RationalPoint.unipotent R.χ).equivMapOfInjective j hj.injective).trans
      (MulEquiv.subgroupCongr hU.symm)
  have hs₀ : ∀ n, (s₀ n : G) = j n.val := fun n => by
    simp [s₀, MulEquiv.subgroupCongr_apply, Subgroup.coe_equivMapOfInjective_apply]
  have hemb : IsEmbedding (fun n : RationalPoint.unipotent R.χ => j n.val) :=
    hj.isEmbedding.comp IsEmbedding.subtypeVal
  let s : RationalPoint.unipotent R.χ ≃ₜ* P.U :=
    { s₀ with
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact hemb.continuous
      continuous_invFun := by
        rw [hemb.continuous_iff]
        have he : (fun n : RationalPoint.unipotent R.χ => j n.val) ∘ s₀.symm =
            fun u : P.U => (u : G) := by
          funext u
          simp only [Function.comp, ← hs₀, MulEquiv.apply_symm_apply]
        exact he ▸ continuous_subtype_val }
  have hs : ∀ n, (s n : G) = j n.val := hs₀
  have : BorelSpace (RationalPoint.unipotent R.χ) := Subtype.borelSpace _
  have : BorelSpace P.U := Subtype.borelSpace _
  have : SecondCountableTopology (RationalPoint.unipotent R.χ) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let e : RationalPoint.unipotent R.χ ≃ᵐ P.U := s.toHomeomorph.toMeasurableEquiv
  have hdu : (P.du.map s.symm).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map _ _
  refine ⟨s, P.du.map s.symm, hs, hdu, inferInstance, ⟨e.measurable, e.map_map_symm⟩, ?_, ?_⟩
  · intro b g
    obtain ⟨q, rfl⟩ := f.surjective g
    rw [hPi]
    exact ((hcomm b q).map j).symm
  -- The exponential chart.
  let ζ : (α → F) → RationalPoint.levi R.χ := fun x => ⟨rationalPoints.map k (E x), hk (E x)⟩
  have hcompat : ∀ x, R.Compatible (ζ x) := by
    intro x
    refine R.compatible_of_isNilpotent (ζ x) (fun b => ?_)
      ⟨Module.finrank F (RationalLie.Space R.G), ?_⟩
    · show R.a b * ζ x = ζ x * R.a b
      exact Subtype.ext (hcomm b (E x)).eq
    · have h := ((hEmat _ ((Lie.adjointRepresentation (Lie.finiteCoordinates R.G)).restrict
        k)).1 (-x)).2
      rw [MatrixRepresentation.rationalMatrix_restrict, hEinv] at h
      have he : ((ζ x : rationalPoints R.G))⁻¹ = (E x)⁻¹ ≫ k.hom.hom :=
        (map_inv (rationalPoints.map k) (E x)).symm
      rw [he]
      exact h
  -- Right orbit maps.
  let hC : M ≃ₜ Y := (C.rightChart o).toHomeomorphOfContinuousOpen
    (P.levi.continuous_right.comp (continuous_const.prodMk continuous_id)) (P.levi.open_right o)
  let hB : G ≃ₜ X := (B.rightChart (P.j o)).toHomeomorphOfContinuousOpen
    (P.ambient.continuous_right.comp (continuous_const.prodMk continuous_id))
    (P.ambient.open_right (P.j o))
  have hBa : ∀ g, hB g = B.right (P.j o) g := fun g => rfl
  have hξ : IsClosedEmbedding (fun x => C.right o (f (E x))) :=
    hC.isClosedEmbedding.comp (f.toHomeomorph.isClosedEmbedding.comp hEc)
  have hprod : IsClosedEmbedding
      (fun p : (α → F) × RationalPoint.unipotent R.χ => (C.right o (f (E p.1)), s p.2)) :=
    hξ.prodMap s.toHomeomorph.isClosedEmbedding
  have hcomp := P.product.comp hprod
  have hfun : (fun q : Y × P.U => B.right (P.j q.1) q.2.val) ∘
      (fun p : (α → F) × RationalPoint.unipotent R.χ => (C.right o (f (E p.1)), s p.2)) =
      hB ∘ j ∘ (fun p : (α → F) × RationalPoint.unipotent R.χ => (ζ p.1).val * p.2.val) := by
    funext p
    simp only [Function.comp, hBa, hs, map_mul]
    rw [P.right, hPi, ← B.right_mul]
  rw [hfun] at hcomp
  have hclosed : IsClosedEmbedding
      (fun p : (α → F) × RationalPoint.unipotent R.χ => (ζ p.1).val * p.2.val) := by
    refine hj.of_comp_iff.mp ?_
    have h2 := hB.symm.isClosedEmbedding.comp hcomp
    have h3 : ⇑hB.symm ∘ (⇑hB ∘ j ∘
        fun p : (α → F) × RationalPoint.unipotent R.χ => (ζ p.1).val * p.2.val) =
        j ∘ fun p : (α → F) × RationalPoint.unipotent R.χ => (ζ p.1).val * p.2.val := by
      funext p
      simp only [Function.comp, Homeomorph.symm_apply_apply]
    rw [h3] at h2
    exact h2
  refine ⟨E, ζ, fun x => (hEg x (E x)).2 rfl, fun x => rfl, hcompat, hclosed, ?_⟩
  intro ξ
  -- The origin commutes with the Levi points.
  have hjinj : Function.Injective P.j := fun y₁ y₂ h => by
    have h' : B.right (P.j y₁) ((1 : P.U) : G) = B.right (P.j y₂) ((1 : P.U) : G) := by
      rw [OneMemClass.coe_one, B.right_one, B.right_one]
      exact h
    have h'' : (fun q : Y × P.U => B.right (P.j q.1) q.2.val) (y₁, 1) =
        (fun q : Y × P.U => B.right (P.j q.1) q.2.val) (y₂, 1) := h'
    exact congrArg Prod.fst (P.product.injective h'')
  have hcommo : ∀ m : M, C.left m o = C.right o m := by
    intro m
    obtain ⟨q, rfl⟩ := f.surjective m
    apply hjinj
    rw [P.left, P.right, hPi, ho]
  refine ⟨fun x => ?_, ?_⟩
  · show P.j (C.right o (f (E x))) = _
    rw [P.right, hPi]
  · intro X₀ p hp q x hx
    have hnat : IsLieExponential G₀ (q⁻¹ • X₀) (q⁻¹ * p * q⁻¹⁻¹) :=
      ((exponentialNaturality F G₀).2 q⁻¹ X₀).2 p hp
    rw [inv_inv, hx] at hnat
    have hEx : E x = q⁻¹ * p * q := (hEg x _).1 hnat
    show C.right o (f (E x)) = C.right (C.left (f q)⁻¹ (C.right o (f p))) (f q)
    rw [hEx, map_mul, map_mul, map_inv, ← C.commute, hcommo, C.right_mul, C.right_mul]

/-- MW II.1.5: the unipotent orbit chart in a twisted Levi. -/
theorem raoLeviStatement : RaoLeviStatement.{t,u,v,w,z} :=
  raoLeviStatement_of_exponential raoExponential

end Langlands.Endoscopy.Weighted.Unramified
