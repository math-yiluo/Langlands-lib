import Langlands.GroupScheme.Dynamic.IwasawaDeterminantSignStatement
import Langlands.Endoscopy.Weighted.HyperspecialExponential.Coordinates
import Langlands.Endoscopy.Weighted.LeviLatticeActualProof
import Langlands.GroupScheme.SplitExistence.LieWeights
import Langlands.GroupScheme.IntegralModel.HyperspecialMaximalSplitTorus
import Langlands.GroupScheme.Rational.SplitTorusFactorization
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Rational.TorusSplitPart
import Langlands.Endoscopy.Weighted.CentralizerGoodPosition

/-! # Integral adjoint position for generic cocharacters of integral models

For a reductive integral model `M` of `G` over `𝒪[F]` and a cocharacter `χ` of `M`, the theorem
`adjointIntegralPosition_genericCocharacter` shows that the integral points `M(𝒪)` and the
generic cocharacter of `χ` are in integral adjoint position
(`Langlands.GroupScheme.Dynamic.AdjointIntegralPosition`): in coordinates adapted to the Lie
lattice of `M`, the adjoint action of `M(𝒪)` and every weight projector of `Ad ∘ χ` are
integral matrices. The theorem `exists_genericCocharacter_eq` lifts the cocharacters of central
split tori of a Levi model to cocharacters of the ambient model. Together they give the integral
adjoint position of the Levi-torus cocharacters on the twisted side
(`TwistedLeviModel.adjointIntegralPosition`) and on the centralizer side
(`CentralizerLevi.adjointIntegralPosition`) of the descent in Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §4.3. -/

noncomputable section

universe u v w w'

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Matrix

namespace Langlands.Endoscopy.Weighted.CentralizerAdjointPosition

open GroupScheme GroupScheme.Lie

set_option backward.isDefEq.respectTransparency false

section Field

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {d : ℕ} (c : FiniteCoordinates G d)
  (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)

omit [Field k] in
/-- Collapsing a sum over exponents to the single term of a given exponent. -/
theorem sum_ite_const {L V : Type*} [AddCommMonoid L] [AddCommMonoid V]
    (w : (PUnit.{u + 1} → ℤ) →₀ L) (g : L → V) (hg : g 0 = 0) (a : ℤ) :
    ∑ m ∈ w.support, (if a = m PUnit.unit then g (w m) else 0) = g (w fun _ => a) := by
  classical
  rw [Finset.sum_eq_single (fun _ => a)]
  · simp
  · intro m _ hm
    rw [ite_eq_right_iff]
    intro ham
    exact absurd (funext fun u => by cases u; exact ham.symm) hm
  · intro ha
    rw [Finsupp.notMem_support_iff.mp ha, hg]
    simp

omit [Field k] in
/-- The coefficient of a finite sum of Laurent polynomials. -/
theorem laurent_coeff_sum {k : Type u} [CommRing k] {J : Type*} (s : Finset J)
    (f : J → LaurentPolynomial k) (a : ℤ) :
    (∑ i ∈ s, f i).coeff a = ∑ i ∈ s, (f i).coeff a := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]

omit [Field k] in
/-- The coefficient of a Laurent polynomial times a constant. -/
theorem laurent_coeff_mul_algebraMap {k : Type u} [CommRing k] (p : LaurentPolynomial k)
    (r : k) (a : ℤ) : (p * algebraMap k (LaurentPolynomial k) r).coeff a = p.coeff a * r := by
  rw [← LaurentPolynomial.C_eq_algebraMap, ← LaurentPolynomial.single_eq_C]
  simpa using AddMonoidAlgebra.coeff_mul_single_add p r 0 a

omit [Field k] in
/-- The coefficients of the monomial `T ^ n`. -/
theorem laurent_coeff_T {k : Type u} [Semiring k] (n a : ℤ) :
    (LaurentPolynomial.T n : LaurentPolynomial k).coeff a = if a = n then 1 else 0 := by
  classical
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases han : a = n
  · subst han; simp
  · simp [han, Ne.symm han]

omit [Field k] in
/-- Comparing `T ^ a`-coefficients in `W v = T ^ n v`, for a vector `v` of constants. -/
theorem laurent_coeff_extract {k : Type u} [CommRing k] {d : ℕ}
    (W : Matrix (Fin d) (Fin d) (LaurentPolynomial k)) (v : Fin d → k) (n a : ℤ)
    (h : W *ᵥ (fun i => algebraMap k (LaurentPolynomial k) (v i)) =
      (LaurentPolynomial.T n : LaurentPolynomial k) •
        fun i => algebraMap k (LaurentPolynomial k) (v i)) :
    Matrix.of (fun i j => (W i j).coeff a) *ᵥ v = if a = n then v else 0 := by
  funext i
  have hi := congrArg (fun w => (w i).coeff a) h
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, laurent_coeff_sum,
    laurent_coeff_mul_algebraMap] at hi
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [hi, laurent_coeff_T]
  split_ifs <;> simp

/-- The matrix of `Ad ∘ ν` at the universal Laurent point is the weight matrix of `Ad ∘ ν`. -/
theorem affineMatrix_eq_weightMatrix :
    ((adjointRepresentation c).affineMatrix (CommAlgCat.of (CommRingCat.of k) (LaurentPolynomial k))
      ((Gm.algebraPointsEquiv (LaurentPolynomial k)).symm
        (GeneralLinear.cocharacterLaurentUnit (CommRingCat.of k)) ≫ ν.hom.hom)) =
      GeneralLinear.weightMatrix (ν ≫ adjointRepresentation c) := by
  rw [GeneralLinear.weightMatrix, GeneralLinear.cocharacterUnitsHom_apply,
    MatrixRepresentation.affineMatrix_apply, Grp.comp_hom_hom, Category.assoc]

/-- The character `t ↦ t ^ n` takes the value `T ^ n` at the universal Laurent point. -/
theorem characterValue_laurent (n : ℤ) :
    (Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of k)) n)
      ((Gm.algebraPointsEquiv (LaurentPolynomial k)).symm
        (GeneralLinear.cocharacterLaurentUnit (CommRingCat.of k))) : LaurentPolynomial k) =
      LaurentPolynomial.T n := by
  rw [SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom]
  change ((Gm.algebraPointsEquiv (LaurentPolynomial k)
    ((Gm.algebraPointsEquiv (LaurentPolynomial k)).symm
        (GeneralLinear.cocharacterLaurentUnit (CommRingCat.of k))) ^ n :
      (LaurentPolynomial k)ˣ) : LaurentPolynomial k) = _
  rw [MulEquiv.apply_symm_apply, GeneralLinear.cocharacterLaurentUnit_zpow]

/-- In natural Lie coordinates, the weight projector `E_a` of the cocharacter `Ad ∘ ν` of
`GL(Lie G)` fixes the coordinate vector of a weight vector of weight `a` of `ν`, and kills the
coordinate vector of a weight vector of any other weight. -/
theorem weightProjector_mulVec_of_mem {n : ℤ} {X : Additive (lieKernel G k)}
    (hX : X ∈ weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) n)) (a : ℤ) :
    GeneralLinear.weightProjector (ν ≫ adjointRepresentation c) a *ᵥ
        c.equiv (CommAlgCat.of (CommRingCat.of k) k) X =
      if a = n then c.equiv (CommAlgCat.of (CommRingCat.of k) k) X else 0 := by
  classical
  have h := hX (LaurentPolynomial k) ((Gm.algebraPointsEquiv (LaurentPolynomial k)).symm
    (GeneralLinear.cocharacterLaurentUnit (CommRingCat.of k)))
  have h2 := congrArg (c.equiv (CommAlgCat.of (CommRingCat.of k) (LaurentPolynomial k))) h
  rw [← adjointRepresentation_affineAction, map_smul,
    MatrixRepresentation.affineAction_apply, characterValue_laurent,
    affineMatrix_eq_weightMatrix] at h2
  have hv : c.equiv (CommAlgCat.of (CommRingCat.of k) (LaurentPolynomial k))
      (lieKernelMapLinear G (Algebra.ofId k (LaurentPolynomial k)) X) =
        fun i => algebraMap k (LaurentPolynomial k)
          (c.equiv (CommAlgCat.of (CommRingCat.of k) k) X i) :=
    c.naturality (CommAlgCat.ofHom (Algebra.ofId k (LaurentPolynomial k))) X
  have h3 : (GeneralLinear.weightMatrix (ν ≫ adjointRepresentation c) :
      Matrix (Fin d) (Fin d) (LaurentPolynomial k)) *ᵥ
        (fun i => algebraMap k (LaurentPolynomial k)
          (c.equiv (CommAlgCat.of (CommRingCat.of k) k) X i)) =
      (LaurentPolynomial.T n : LaurentPolynomial k) • (fun i => algebraMap k (LaurentPolynomial k)
          (c.equiv (CommAlgCat.of (CommRingCat.of k) k) X i)) := by
    rw [← hv]
    exact h2
  exact laurent_coeff_extract _ _ n a h3

end Field

section Model

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

local notation "A₀" => CommAlgCat.of (CommRingCat.of F) F

/-- In coordinates in which the Lie lattice of a model is exactly the set of integral
coordinate vectors, a matrix that maps the coordinate vectors of lattice elements to coordinate
vectors of lattice elements has integral entries. -/
theorem integral_of_preserves (M : IntegralModel ↥𝒪[F] F G) {d : ℕ}
    (c : FiniteCoordinates G d)
    (hc : ∀ x, x ∈ hyperspecialLattice M ↔ ∀ j, c.equiv A₀ x j ∈ 𝒪[F])
    (P : Matrix (Fin d) (Fin d) F)
    (hP : ∀ x ∈ hyperspecialLattice M,
      ∃ y ∈ hyperspecialLattice M, P *ᵥ c.equiv A₀ x = c.equiv A₀ y) :
    ∀ i j, P i j ∈ 𝒪[F] := by
  intro i j
  let x := (c.equiv A₀).symm (Pi.single j 1)
  have he : c.equiv A₀ x = Pi.single j 1 := (c.equiv A₀).apply_symm_apply _
  have hx : x ∈ hyperspecialLattice M := by
    rw [hc, he]
    intro l
    by_cases hlj : l = j <;> simp [hlj]
  obtain ⟨y, hy, hxy⟩ := hP x hx
  have hp := (hc y).mp hy i
  rw [← hxy, he, Matrix.mulVec_single_one] at hp
  exact hp

set_option backward.isDefEq.respectTransparency true in
/-- **Integral adjoint position of a generic cocharacter.** Let `M` be a reductive integral
model of `G` over `𝒪[F]` and `χ` a cocharacter of the model. Then the integral points of `M`
and the generic cocharacter of `χ` are in integral adjoint position. -/
theorem adjointIntegralPosition_genericCocharacter [LocallyOfFiniteType G.X.hom]
    (M : IntegralModel ↥𝒪[F] F G) (hM : IsReductive M.group)
    (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group) :
    Dynamic.AdjointIntegralPosition M.integralPoints (M.genericCocharacter χ) := by
  classical
  obtain ⟨c, hc⟩ := IntegralExponential.exists_coordinates M hM
  refine ⟨_, c, ?_, ?_⟩
  · intro g hg
    apply integral_of_preserves M c hc
    intro x hx
    refine ⟨GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G g) x,
      M.adjoint_mem_lieLattice hg hx, ?_⟩
    rw [← MatrixRepresentation.affineAction_apply]
    exact adjointRepresentation_affineAction c A₀ _ x
  · intro a
    apply integral_of_preserves M c hc
    intro x hx
    have : Smooth M.group.X.hom := hM.smooth
    obtain ⟨X, hX⟩ := hx
    let e : M.LieModule → Additive (lieKernel G F) := fun Y =>
      GenericLie.equiv ↥𝒪[F] G (M.lieMap Y)
    have hmem : ∀ m, e (DynamicRingLie.weightCoeffs (↥𝒪[F]) M.group χ X m) ∈
        weightSpace (M.genericCocharacter χ)
          (Gm.powerHom (Spec (CommRingCat.of F)) (m PUnit.unit)) := fun m =>
      LeviLatticeActual.lieMap_mem_weightSpace M χ _
        (LeviLatticeActual.weightCoeffs_mem' χ X m)
    have hw := DynamicRingLie.weightCoeffs_sum (↥𝒪[F]) M.group χ X
    generalize DynamicRingLie.weightCoeffs (↥𝒪[F]) M.group χ X = w at hmem hw
    have hsum : x = w.sum fun _ Y => e Y := by
      have h1 : e X = x := hX
      rw [← h1, ← hw]
      exact map_finsuppSum M.lieMap.toAddMonoidHom w fun _ y => y
    have hcs : c.equiv A₀ x = ∑ m ∈ w.support, c.equiv A₀ (e (w m)) := by
      rw [hsum]
      exact map_sum (c.equiv A₀).toLinearMap.toAddMonoidHom _ _
    refine ⟨e (w fun _ => a), ⟨_, rfl⟩, ?_⟩
    rw [hcs, Matrix.mulVec_sum]
    rw [Finset.sum_congr rfl fun m _ => weightProjector_mulVec_of_mem c _ (hmem m) a]
    have he0 : e 0 = 0 := M.lieMap.map_zero
    exact sum_ite_const w (fun y => c.equiv A₀ (e y))
      ((congrArg (c.equiv A₀) he0).trans (c.equiv A₀).map_zero) a

end Model

section Lift

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Integral lift of a central cocharacter.** Let `N` be an integral model of a connected
reductive group `H` with connected reductive special fibre, mapping to an integral model `M` of
`G` over `f : H ⟶ G`. For every central homomorphism `κ : A ⟶ H` from a split torus and every
cocharacter `ν` of `A`, the cocharacter `f ∘ κ ∘ ν` of `G` is the generic cocharacter of a
cocharacter of the model `M`. -/
theorem exists_genericCocharacter_eq {H G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] (hH : IsConnectedReductive H) (N : IntegralModel ↥𝒪[F] F H)
    (hN : IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj N.group))
    (M : IntegralModel ↥𝒪[F] F G) {f : H ⟶ G} (φ : N.Hom M f)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (hA : IsSplitTorus A.toGrp)
    {κ : A.toGrp ⟶ H} (hκ : IsCentral κ) (ν : cocharacterLattice A) :
    ∃ χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group,
      M.genericCocharacter χ = CommGroupScheme.groupHom ν ≫ κ ≫ f := by
  obtain ⟨S, jS, hS, -, -, hmax⟩ :=
    IntegralModel.exists_maximalSplitTorus_of_reductive_localField hH N hN
  obtain ⟨D, π, i, hi, hπ, hc⟩ := IsSplitTorus.exists_factor_isSplitSubtorus' hA κ
  have hid : IsClosedSubgroup (𝟙 H) := by
    change IsClosedImmersion (𝟙 H.X.left)
    infer_instance
  have hmax' : IsMaximalSplitTorus (N.genericTorusMap S jS ≫ 𝟙 H) := by simpa using hmax
  obtain ⟨g, hg⟩ :=
    IsCentralSplitTorus.exists_factor_of_isMaximalSplitTorus hid hmax' ⟨hi, hc hκ⟩
  let ρ : cocharacterLattice ((CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj S) :=
    Additive.ofMul (CommGroupScheme.groupHom ν ≫ π ≫ g)
  obtain ⟨νR, hνR⟩ :=
    (hS.cocharacterLattice_baseChange_bijective (Spec.algebraMap ↥𝒪[F] F) S).surjective ρ
  refine ⟨CommGroupScheme.groupHom νR ≫ jS ≫ φ.hom, ?_⟩
  have key : (Gm.baseChangeIso (Spec.algebraMap ↥𝒪[F] F)).inv ≫
      (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map (CommGroupScheme.groupHom νR) =
        CommGroupScheme.groupHom ν ≫ π ≫ g := by
    change CommGroupScheme.groupHom
      (cocharacterLattice.baseChange (Spec.algebraMap ↥𝒪[F] F) S νR) = _
    rw [hνR]
    rfl
  have hg' : g ≫ (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map jS ≫
      N.genericIso.hom = i := by
    simpa [IntegralModel.genericTorusMap] using hg
  change (Gm.baseChangeIso (Spec.algebraMap ↥𝒪[F] F)).inv ≫
      (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map
        (CommGroupScheme.groupHom νR ≫ jS ≫ φ.hom) ≫ M.genericIso.hom = _
  simp only [Functor.map_comp, Category.assoc]
  rw [φ.generic_comm, reassoc_of% key, reassoc_of% hg', reassoc_of% hπ]

end Lift

end Langlands.Endoscopy.Weighted.CentralizerAdjointPosition

namespace Langlands.Endoscopy.Weighted

open GroupScheme CentralizerAdjointPosition

section Twisted

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
  {Rr : RootRealization i R} {δ : G ⟶ G} {θ : rationalPoints M ≃* rationalPoints M}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The map from a Levi torus `A` of `m : M ⟶ G` to `M` is central: `M` is the centralizer of
`A` in `G`, embedded by a monomorphism. -/
theorem LeviTorus.isCentral_fM_of_torusCentralizer (V : LeviTorus Rr m δ θ) : IsCentral V.fM := by
  have : Mono m.hom.hom := V.centralizer.1
  intro T x W a g
  have hg : g ≫ m.hom.hom ∈
      (torusCentralizer (CommGroupScheme.groupHom V.f ≫ i)).carrier W := by
    rw [← V.centralizer.2]
    exact SubgroupFunctor.mem_range.2 ⟨g, rfl⟩
  have hc := hg W (𝟙 _) (a ≫ x)
  rw [Category.id_comp] at hc
  have e : (a ≫ x) ≫ (CommGroupScheme.groupHom V.f ≫ i).hom.hom =
      (a ≫ x ≫ V.fM.hom.hom) ≫ m.hom.hom := by
    rw [← V.inLevi]
    simp only [Grp.comp_hom_hom, Category.assoc]
  rw [e] at hc
  apply (cancel_mono m.hom.hom).1
  rw [MonObj.mul_comp, MonObj.mul_comp]
  exact hc.symm.eq

/-- **Integral adjoint position on the twisted side.** For a Levi torus `A` of `m : M ⟶ G` and
every cocharacter `ν` of `A`, the hyperspecial subgroup `K = 𝒢(𝒪)` of `G(F)` and the cocharacter
`m ∘ f_M ∘ ν` of `G` are in integral adjoint position. -/
theorem TwistedLeviModel.adjointIntegralPosition (T : TwistedLeviModel B U m)
    (V : LeviTorus Rr m δ θ) (ν : cocharacterLattice V.torus) :
    Dynamic.AdjointIntegralPosition T.ambient.integralPoints
      (CommGroupScheme.groupHom ν ≫ V.fM ≫ m) := by
  have hM := isConnectedReductive_of_integralModel T.levi T.redM
  have hG := isConnectedReductive_of_integralModel T.ambient T.redG
  have : IsAffineHom M.X.hom := hM.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨χ, hχ⟩ := exists_genericCocharacter_eq hM T.levi
    (T.redM.isConnectedReductive_algebraMap 𝓀[F]) T.ambient T.inclusion V.split
    V.isCentral_fM_of_torusCentralizer ν
  rw [← hχ]
  exact adjointIntegralPosition_genericCocharacter T.ambient T.redG χ

/-- The twisted-side integral adjoint position, for the cocharacter `i ∘ f ∘ ν` of `G` read
through the realization `i : A₀ ⟶ G` of the Levi torus. -/
theorem TwistedLeviModel.adjointIntegralPosition_realization (T : TwistedLeviModel B U m)
    (V : LeviTorus Rr m δ θ) (ν : cocharacterLattice V.torus) :
    Dynamic.AdjointIntegralPosition T.ambient.integralPoints
      (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom V.f ≫ i) := by
  rw [← V.inLevi]
  exact T.adjointIntegralPosition V ν

end Twisted

section Centralizer

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
  {T : TwistedLeviModel B U m} {H : Type w} [Group H] [TopologicalSpace H]
  {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j} {C : CentralizerModel P}
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
  {Rr : RootRealization i₀ R} {δ : P.D ⟶ P.D}

/-- **Integral adjoint position on the centralizer side.** For a Levi torus `A` of a Levi
`R ⊇ T*` of the connected centralizer `D` and every cocharacter `ν` of `A`, the hyperspecial
subgroup `K_D = 𝒟(𝒪)` of `D(F)` and the cocharacter `ν` of `D` are in integral adjoint
position. -/
theorem CentralizerLevi.adjointIntegralPosition (L : CentralizerLevi C)
    {θ : rationalPoints L.R ≃* rationalPoints L.R} (V : LeviTorus Rr (L.l ≫ L.p) δ θ)
    (ν : cocharacterLattice V.torus) :
    Dynamic.AdjointIntegralPosition C.model.integralPoints
      (CommGroupScheme.groupHom ν ≫ V.fM ≫ L.l ≫ L.p) := by
  have hD := isConnectedReductive_of_integralModel C.model C.reductive
  have hT := isConnectedReductive_of_integralModel C.torusModel C.torusReductive
  have : IsAffineHom C.torus.toGrp.X.hom := hT.isAffineHom
  have : Smooth P.D.X.hom := hD.smooth
  have : IsClosedImmersion C.t.hom.hom.left := C.maximal.1.2.1
  have : Mono C.t.hom.hom := Over.mono_of_mono_left _
  have hrep : (torusCentralizer C.t).IsRepresentedBy C.t :=
    ⟨inferInstance, (maximalTorusCentralizer F P.D hD C.torus C.t C.maximal.1).symm⟩
  let φ := hrep.liftOfLE (V.fM ≫ L.l ≫ L.p) (L.range_le_torusCentralizer V)
  have hφ : φ ≫ C.t = V.fM ≫ L.l ≫ L.p := hrep.liftOfLE_comp _ _
  obtain ⟨χ, hχ⟩ := exists_genericCocharacter_eq hT C.torusModel
    (C.torusReductive.isConnectedReductive_algebraMap 𝓀[F]) C.model C.torusIntegral V.split
    (isCentral_to_commGroupScheme φ) ν
  rw [← hφ, ← hχ]
  exact adjointIntegralPosition_genericCocharacter C.model C.reductive χ

/-- The centralizer-side integral adjoint position, for the cocharacter `i₀ ∘ f ∘ ν` of `D` read
through the realization `i₀ : A₀ ⟶ D` of the Levi torus. -/
theorem CentralizerLevi.adjointIntegralPosition_realization (L : CentralizerLevi C)
    {θ : rationalPoints L.R ≃* rationalPoints L.R} (V : LeviTorus Rr (L.l ≫ L.p) δ θ)
    (ν : cocharacterLattice V.torus) :
    Dynamic.AdjointIntegralPosition C.model.integralPoints
      (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom V.f ≫ i₀) := by
  rw [← V.inLevi]
  exact L.adjointIntegralPosition V ν

end Centralizer

end Langlands.Endoscopy.Weighted
