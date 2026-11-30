import Langlands.BaseChange.AssociatedInducedTrace
import Langlands.BaseChange.RelativeNormalizedTensorTrace
import Langlands.BaseChange.TwistedCharacter.ProductMeasureTrace
import Langlands.BaseChange.TwistedCharacter.ExternalSlotExpansion
import Langlands.Representation.Exponents.CuspidalInductionJacquetConstituentConditional
import Langlands.Representation.Classification.ProductLeviMinimalIndex
import Langlands.Representation.Tensor.FlattenedGLRefinement
import Langlands.Representation.CuspidalSupport.LeviAdmissibleFactorizationProof
import Langlands.Representation.Exponents.CuspidalInductionJacquetConstituentReduction
import Langlands.Representation.Tensor.ExternalSubquotient
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.BaseChange.NormalizedProductEntrywiseAut

/-! # Twisted traces of associated relative inductions of tensor coefficients -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric Induction MeasureTheory HarmonicAnalysis CuspidalSupport

universe u v z uI uG uV

section Product

variable {ι : Type uI} [Fintype ι] [DecidableEq ι]
  {H : ι → Type uG} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
  [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
  [∀ i, TotallyDisconnectedSpace (H i)]
  [MeasurableSpace (∀ i, H i)] [BorelSpace (∀ i, H i)]
  {V W : ι → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]

/-- Equality of the factor twisted distributions, for every Haar measure on each
factor, gives equality of the twisted distributions of the external tensor
products for any Haar measure on the product. -/
theorem twistedDistribution_external_congr (μ : Measure (∀ i, H i)) [μ.IsHaarMeasure]
    (X : ∀ i, Representation ℂ (H i) (V i)) (hX : ∀ i, IsAdmissible (X i))
    (A : ∀ i, Module.End ℂ (V i))
    (Y : ∀ i, Representation ℂ (H i) (W i)) (hY : ∀ i, IsAdmissible (Y i))
    (C : ∀ i, Module.End ℂ (W i))
    (h : ∀ i, letI : MeasurableSpace (H i) := borel (H i)
      haveI : BorelSpace (H i) := ⟨rfl⟩
      ∀ (ν : Measure (H i)) [ν.IsHaarMeasure],
        twistedDistribution ν (X i) (hX i) (A i) = twistedDistribution ν (Y i) (hY i) (C i)) :
    twistedDistribution μ (FiniteTensor.external X) (FiniteTensor.isAdmissible_external X hX)
        (PiTensorProduct.map A) =
      twistedDistribution μ (FiniteTensor.external Y) (FiniteTensor.isAdmissible_external Y hY)
        (PiTensorProduct.map C) := by
  let _ : ∀ i, MeasurableSpace (H i) := fun i => borel (H i)
  have _ : ∀ i, BorelSpace (H i) := fun i => ⟨rfl⟩
  let ν : ∀ i, Measure (H i) := fun _ => Measure.haar
  obtain ⟨c, -, hc⟩ := productMeasureTwistedTrace.{uI,uG,uV} μ ν
  apply distribution_ext_piTensor
  intro f
  rw [hc X hX A f, hc Y hY C f]
  congr 1
  exact Finset.prod_congr rfl fun i _ => congrArg (fun D : Distribution (H i) => D (f i))
    (h i (ν i))

end Product

section Tensor

variable {ι : Type*} {s t s' t' : ι → Type*}
  [∀ i, AddCommGroup (s i)] [∀ i, Module ℂ (s i)] [∀ i, AddCommGroup (t i)] [∀ i, Module ℂ (t i)]
  [∀ i, AddCommGroup (s' i)] [∀ i, Module ℂ (s' i)]
  [∀ i, AddCommGroup (t' i)] [∀ i, Module ℂ (t' i)]

/-- Factorwise commuting squares of linear equivalences give a commuting square of
their tensor products. -/
theorem piTensor_congr_comm (f : ∀ i, s i ≃ₗ[ℂ] t i) (g : ∀ i, s i ≃ₗ[ℂ] s' i)
    (f' : ∀ i, s' i ≃ₗ[ℂ] t' i) (g' : ∀ i, t i ≃ₗ[ℂ] t' i)
    (h : ∀ i x, g' i (f i x) = f' i (g i x)) (x : PiTensorProduct ℂ s) :
    PiTensorProduct.congr g' (PiTensorProduct.congr f x) =
      PiTensorProduct.congr f' (PiTensorProduct.congr g x) := by
  have hc : (PiTensorProduct.congr g').toLinearMap ∘ₗ (PiTensorProduct.congr f).toLinearMap =
      (PiTensorProduct.congr f').toLinearMap ∘ₗ (PiTensorProduct.congr g).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro y
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      PiTensorProduct.congr_tprod, h]
  exact LinearMap.congr_fun hc x

end Tensor

section Blocks

variable {K : Type*} [Field K] {n : ℕ} {B : BlockShape n} {Q S : BlockRefinement B}

/-- A block-diagonal permutation conjugating the flattened Levis conjugates every
inner Levi to the corresponding inner Levi. -/
theorem conjugatesLevi_block_of_blockPermOf {τ : ∀ i, Equiv.Perm (Fin (B.size i))}
    (hw : ConjugatesLevi (F := K) (B.flatten Q) (B.flatten S) (blockPermOf B τ))
    (i : Fin B.length) : ConjugatesLevi (F := K) (Q i) (S i) (τ i) := by
  rw [TotalConjugatingCount.conjugatesLevi_iff] at hw ⊢
  intro x y
  have hxy := hw (B.index i x) (B.index i y)
  rwa [blockPermOf_index, blockPermOf_index,
    ProductLeviMinimalIndex.blockIndex_flatten_index_eq_iff,
    ProductLeviMinimalIndex.blockIndex_flatten_index_eq_iff] at hxy

end Blocks

section Generic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [IsModuleTopology F E]

local notation "T₀" => LocalFieldData.ofInstances E

private local instance (m : ℕ) : T2Space (GeneralLinear m E) :=
  LocalFieldTopology.generalLinear_t2Space E m
private local instance (m : ℕ) : LocallyCompactSpace (GeneralLinear m E) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace E m
private local instance (m : ℕ) : TotallyDisconnectedSpace (GeneralLinear m E) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
private local instance (m : ℕ) : SecondCountableTopology (GeneralLinear m E) :=
  (LocalFieldData.ofInstances E).generalLinearSecondCountableTopology m

variable (σ : E ≃ₐ[F] E) {n : ℕ} (B : BlockShape n) (Q S : BlockRefinement B)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- Relative inductions of isomorphic coefficients, with twisting operators matched
by the isomorphism, have equal twisted distributions. -/
theorem relInduced_twistedDistribution_congr {C : BlockShape n}
    [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)]
    (μ : Measure (B.Levi E)) [μ.IsHaarMeasure]
    {X Y : Type z} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (Ξ : Representation ℂ (C.Levi E) X) (Ψ : Representation ℂ (C.Levi E) Y)
    (b : Ξ.Equiv (Ξ.comp (leviAut σ C).toMonoidHom))
    (c : Ψ.Equiv (Ψ.comp (leviAut σ C).toMonoidHom))
    (f : Ξ.Equiv Ψ) (hf : ∀ x, f (b x) = c (f x))
    (hI : IsAdmissible (smoothInduced (relParabolic E B C) (Ξ.comp (relProjection E B C))))
    (hJ : IsAdmissible (smoothInduced (relParabolic E B C) (Ψ.comp (relProjection E B C)))) :
    twistedDistribution μ _ hI (relInducedSigmaIntertwiner σ B C Ξ b).toLinearMap =
      twistedDistribution μ _ hJ (relInducedSigmaIntertwiner σ B C Ψ c).toLinearMap := by
  let f' := smoothInducedEquiv (relParabolic E B C)
    (FiniteTensorFiltration.compCongr f (relProjection E B C))
  refine twistedDistribution_eq_of_equivariant μ _ hI _ hJ _ _ f'.toLinearEquiv
    (fun g x => f'.toIntertwiningMap.isIntertwining _ _ g x) (fun x => ?_)
  apply FiniteProductTensorBijective.smoothFunctions_ext
  intro g
  change f (Induction.eval _ _ (relInducedSigmaIntertwiner σ B C Ξ b x) g) =
    Induction.eval _ _ (relInducedSigmaIntertwiner σ B C Ψ c (f' x)) g
  rw [eval_relInducedSigmaIntertwiner, eval_relInducedSigmaIntertwiner, hf]
  rfl

set_option maxHeartbeats 1600000 in
/-- Associated relative inductions of a coefficient factored as a tensor of
irreducible block representations have equal twisted distributions. The
coefficient twisting operator is a scalar multiple of the tensor of the block
σ-intertwiners, and the two normalizing characters satisfy the inner
half-modulus product formula. -/
theorem relInduced_twistedDistribution_eq_of_tensorFactors
    (hDensity : TwistedCharacterLocalIntegrabilityStatement.{u,v,max v z})
    (l : ℕ) (hE : IsCyclicAlgebra σ l)
    (τ : ∀ i, Equiv.Perm (Fin (B.size i)))
    (hτ : ∀ i, ConjugatesLevi (F := E) (Q i) (S i) (τ i))
    (hw : ConjugatesLevi (F := E) (B.flatten Q) (B.flatten S) (blockPermOf B τ))
    (χQ : (B.flatten Q).Levi E →* ℂˣ) (χS : (B.flatten S).Levi E →* ℂˣ)
    (hχQ : ∀ m, χQ m = ∏ i, LocalFieldData.leviHalfModulus T₀ (Q i)
      (flattenedLeviProductEquiv E B Q m i))
    (hχS : ∀ m, χS m = ∏ i, LocalFieldData.leviHalfModulus T₀ (S i)
      (flattenedLeviProductEquiv E B S m i))
    {V : Type z} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ ((B.flatten Q).Levi E) V)
    (a : ρ.Equiv (ρ.comp (leviAut σ (B.flatten Q)).toMonoidHom))
    {W : (i : Fin B.length) → Fin (Q i).length → Type z}
    [∀ i j, AddCommGroup (W i j)] [∀ i j, Module ℂ (W i j)]
    (π : ∀ i j, Representation ℂ (GeneralLinear ((Q i).size j) E) (W i j))
    (hπ : ∀ i j, IsAdmissible (π i j)) (hπirr : ∀ i j, (π i j).IsIrreducible)
    (A : ∀ i j, SigmaIntertwiner σ ((Q i).size j) (π i j))
    (eρ : ρ.Equiv (flattenedLeviTensor B Q (fun i => (Q i).blockTensor (π i))))
    (s : ℂ)
    (he : ∀ x, eρ (a x) = s • flattenedLeviTensorIntertwiner σ B Q
      (fun i => (Q i).blockTensor (π i)) (fun i => leviTensorIntertwiner σ (Q i) (A i)) (eρ x))
    [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)]
    (μ : Measure (B.Levi E)) [μ.IsHaarMeasure]
    (b : (twist χQ ρ).Equiv ((twist χQ ρ).comp (leviAut σ (B.flatten Q)).toMonoidHom))
    (c : (twist χS (transport (B.flatten Q) (B.flatten S) (blockPermOf B τ) hw ρ)).Equiv
      ((twist χS (transport (B.flatten Q) (B.flatten S) (blockPermOf B τ) hw ρ)).comp
        (leviAut σ (B.flatten S)).toMonoidHom))
    (hb : ∀ x, b x = a x) (hc : ∀ x, c x = a x)
    (hI : IsAdmissible (smoothInduced (relParabolic E B (B.flatten Q))
      ((twist χQ ρ).comp (relProjection E B (B.flatten Q)))))
    (hJ : IsAdmissible (smoothInduced (relParabolic E B (B.flatten S))
      ((twist χS (transport (B.flatten Q) (B.flatten S) (blockPermOf B τ) hw ρ)).comp
        (relProjection E B (B.flatten S))))) :
    twistedDistribution μ _ hI
        (relInducedSigmaIntertwiner σ B (B.flatten Q) (twist χQ ρ) b).toLinearMap =
      twistedDistribution μ _ hJ
        (relInducedSigmaIntertwiner σ B (B.flatten S)
          (twist χS (transport (B.flatten Q) (B.flatten S) (blockPermOf B τ) hw ρ)) c).toLinearMap := by
  classical
  let ρ' := transport (B.flatten Q) (B.flatten S) (blockPermOf B τ) hw ρ
  let π' (i : Fin B.length) := associatedBlockRepresentation (hτ i) (π i)
  let A' (i : Fin B.length) := associatedBlockSigmaIntertwiner (hτ i) σ (π i) (A i)
  have hπ' : ∀ i j, IsAdmissible (π' i j) := fun i j =>
    isAdmissible_comp_continuousMulEquiv _ (associatedBlockReindex (hτ i) j) (hπ _ _)
  let XQ := FiniteTensor.external (fun i => LocalFieldData.normalizedProductInduced T₀ (Q i) (π i))
  let XS := FiniteTensor.external (fun i => LocalFieldData.normalizedProductInduced T₀ (S i) (π' i))
  have hXQi : ∀ i, IsAdmissible (LocalFieldData.normalizedProductInduced T₀ (Q i) (π i)) := fun i =>
    isAdmissible_normalizedProductInduced (Q i) (π i) (hπ i)
  have hXSi : ∀ i, IsAdmissible (LocalFieldData.normalizedProductInduced T₀ (S i) (π' i)) := fun i =>
    isAdmissible_normalizedProductInduced (S i) (π' i) (hπ' i)
  have hXQ : IsAdmissible XQ := FiniteTensor.isAdmissible_external _ hXQi
  have hXS : IsAdmissible XS := FiniteTensor.isAdmissible_external _ hXSi
  let LQ := leviTensorIntertwiner σ B (fun i => inducedSigmaIntertwiner σ (Q i) (A i))
  let LS := leviTensorIntertwiner σ B (fun i => inducedSigmaIntertwiner σ (S i) (A' i))
  -- The coefficient on the target side, factored through the block transports.
  let BT := CuspidalInductionJacquetConstituent.blockTransportEquiv (K := E) B Q S ρ
    (fun i => (Q i).blockTensor (π i)) eρ τ hτ hw
  let R := FiniteTensorFiltration.compCongr
    (FiniteTensorFiltration.externalCongr fun i => associatedLeviTensorEquiv (hτ i) (π i))
    (flattenedLeviProductEquiv E B S).toMonoidHom
  let eρ' : ρ'.Equiv (flattenedLeviTensor B S (fun i => (S i).blockTensor (π' i))) :=
    BT.symm.trans R
  have hBT : ∀ y, BT.symm y = eρ y := fun y => by
    apply EquivLike.injective BT
    rw [Representation.Equiv.apply_symm_apply]
    exact (eρ.symm_apply_apply y).symm
  have hcomm : ∀ y, R (flattenedLeviTensorIntertwiner σ B Q
      (fun i => (Q i).blockTensor (π i)) (fun i => leviTensorIntertwiner σ (Q i) (A i)) y) =
      flattenedLeviTensorIntertwiner σ B S (fun i => (S i).blockTensor (π' i))
        (fun i => leviTensorIntertwiner σ (S i) (A' i)) (R y) := fun y =>
    piTensor_congr_comm _ _ _ _
      (fun i x => associatedLeviTensorEquiv_sigma (hτ i) σ (π i) (A i) x) y
  have he' : ∀ x, eρ' (c x) = s • flattenedLeviTensorIntertwiner σ B S
      (fun i => (S i).blockTensor (π' i)) (fun i => leviTensorIntertwiner σ (S i) (A' i))
      (eρ' x) := by
    intro x
    show R (BT.symm (c x)) = s • flattenedLeviTensorIntertwiner σ B S
      (fun i => (S i).blockTensor (π' i)) (fun i => leviTensorIntertwiner σ (S i) (A' i))
      (R (BT.symm x))
    rw [hBT, hBT, hc, he]
    refine (R.toLinearEquiv.map_smul s _).trans ?_
    congr 1
    exact hcomm _
  -- Both sides are scalar multiples of the tensor twisted distributions.
  obtain ⟨JQ, hJQ⟩ := relativeNormalizedInduction_tensor_twisted_of_prod B Q π χQ hχQ ρ σ b s A eρ
    (fun x => by rw [hb]; exact he x)
  obtain ⟨JS, hJS⟩ := relativeNormalizedInduction_tensor_twisted_of_prod B S π' χS hχS ρ' σ c s A'
    eρ' he'
  have hL : twistedDistribution μ _ hI
      (relInducedSigmaIntertwiner σ B (B.flatten Q) (twist χQ ρ) b).toLinearMap =
      s • twistedDistribution μ XQ hXQ LQ.toLinearMap := by
    rw [← twistedDistribution_smul]
    refine twistedDistribution_eq_of_equivariant μ _ hI XQ hXQ _ _ JQ.symm.toLinearEquiv
      (fun g x => JQ.symm.toIntertwiningMap.isIntertwining _ _ g x) (fun x => ?_)
    apply JQ.injective
    change JQ (JQ.symm _) = JQ.toLinearEquiv (s • LQ (JQ.symm x))
    rw [Representation.Equiv.apply_symm_apply, LinearEquiv.map_smul]
    refine Eq.trans ?_ (hJQ (JQ.symm x))
    rw [Representation.Equiv.apply_symm_apply]
    rfl
  have hR : twistedDistribution μ _ hJ
      (relInducedSigmaIntertwiner σ B (B.flatten S) (twist χS ρ') c).toLinearMap =
      s • twistedDistribution μ XS hXS LS.toLinearMap := by
    rw [← twistedDistribution_smul]
    refine twistedDistribution_eq_of_equivariant μ _ hJ XS hXS _ _ JS.symm.toLinearEquiv
      (fun g x => JS.symm.toIntertwiningMap.isIntertwining _ _ g x) (fun x => ?_)
    apply JS.injective
    change JS (JS.symm _) = JS.toLinearEquiv (s • LS (JS.symm x))
    rw [Representation.Equiv.apply_symm_apply, LinearEquiv.map_smul]
    refine Eq.trans ?_ (hJS (JS.symm x))
    rw [Representation.Equiv.apply_symm_apply]
    rfl
  have hprod : twistedDistribution μ XQ hXQ LQ.toLinearMap =
      twistedDistribution μ XS hXS LS.toLinearMap :=
    twistedDistribution_external_congr μ _ hXQi
      (fun i => (inducedSigmaIntertwiner σ (Q i) (A i)).toLinearMap) _ hXSi
      (fun i => (inducedSigmaIntertwiner σ (S i) (A' i)).toLinearMap) fun i => by
        intro ν _
        exact associatedInducedTwistedDistribution_eq hDensity F E σ l (B.size i) hE
          (B.positive i) (hτ i) (π i) (hπ i) (hπirr i) (A i) ν
  rw [hL, hR, hprod]

end Generic

section Padic

variable {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} (T : D.TopologicalData)

/-- A property of bundled smooth representations of `GL_m` is retained by the
rank cast along an equality `m = m'`. -/
private theorem smoothRep_cast_prop {m m' : ℕ} (h : m = m') :
    letI := T.topology
    ∀ (P : ∀ k, SmoothRep.{0,v,z} ℂ (GeneralLinear k D.Carrier) → Prop)
      (X : SmoothRep.{0,v,z} ℂ (GeneralLinear m D.Carrier)), P m X →
      P m' (h ▸ X : SmoothRep.{0,v,z} ℂ (GeneralLinear m' D.Carrier)) := by
  let _ := T.topology
  subst h
  intro P X hX
  exact hX

variable {F : Type u} [Field F] [Algebra F D.Carrier] (σ : D.Carrier ≃ₐ[F] D.Carrier)

/-- The admissible factorization of a σ-stable irreducible Levi representation
has σ-stable irreducible admissible factors. -/
private theorem exists_sigmaStable_blockFactors {n : ℕ} (C : BlockShape n) (hn : 0 < n) :
    letI := T.topology
    ∀ (P : SmoothRep.{0,v,z} ℂ (C.Levi D.Carrier)),
      P.IsAdmissible → P.IsIrreducible → IsLeviSigmaStable σ C P.representation →
      ∃ A : ∀ i, SmoothRep.{0,v,z} ℂ (GeneralLinear (C.size i) D.Carrier),
        (∀ i, (A i).IsAdmissible ∧ (A i).IsIrreducible ∧
          IsSigmaStable σ (C.size i) (A i).representation) ∧
        Nonempty (P.representation.Equiv (C.blockTensor (fun i => (A i).representation))) := by
  let := T.topology
  intro P hP hi ⟨A⟩
  obtain ⟨R, hRi, hRa, ⟨e⟩⟩ :=
    CuspidalSupport.padicLeviAdmissibleFactorization.{v,z} p D T n hn C P hi hP
  let ρ := fun i => (R i).representation
  let ρ' := fun i => (ρ i).comp (entrywiseAut σ (C.size i)).toMonoidHom
  let A' := (e.symm.trans A).trans
    (FiniteTensorFiltration.compCongr e (leviAut σ C).toMonoidHom)
  let f : (FiniteTensor.external ρ).Equiv (FiniteTensor.external ρ') :=
    A'.trans (equivOfRepresentationEq (blockTensor_comp_leviAut σ C ρ))
  refine ⟨R, fun i => ⟨hRa i, hRi i, ?_⟩, ⟨e⟩⟩
  obtain ⟨fi⟩ := CuspidalInductionJacquetConstituent.nonempty_equiv_of_isSubquotient
    ((CuspidalSupport.isIrreducible_comp_mulEquiv_iff (ρ i) (entrywiseAut σ _)).mpr (hRi i))
    (hRi i) (FiniteTensor.isSubquotient_factor_of_external ρ' ρ hRi
      (WeylBranchPieces.IsSubquotient.of_equiv f.symm) i)
  exact ⟨fi.symm⟩

end Padic

set_option maxHeartbeats 1600000 in
/-- Associated normalized relative inductions of an irreducible admissible σ-pair
have equal twisted distributions, given local integrability of twisted
characters in the induced carrier universe. -/
theorem twistedDistribution_associatedInduction_of_irreducible
    (hDensity : TwistedCharacterLocalIntegrabilityStatement.{u,v,max v z})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (p : ℕ) [Fact p.Prime] (D : PadicField.{v} p) [Algebra F D.Carrier]
    (T : D.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ [IsModuleTopology F D.Carrier] (σ : D.Carrier ≃ₐ[F] D.Carrier)
      (l : ℕ), IsCyclicAlgebra σ l →
    ∀ (n : ℕ) (B : BlockShape n) (Q S : BlockRefinement B)
      (w : Equiv.Perm (Fin n)) (_hwB : w ∈ blockWeyl B)
      (hw : CuspidalSupport.ConjugatesLevi (F := D.Carrier)
        (B.flatten Q) (B.flatten S) w),
    letI := T.leviTopologicalGroup B
    letI := T.leviT2Space B
    letI := T.leviLocallyCompactSpace B
    ∀ [TotallyDisconnectedSpace (B.Levi D.Carrier)] [MeasurableSpace (B.Levi D.Carrier)]
      [BorelSpace (B.Levi D.Carrier)] (μ : Measure (B.Levi D.Carrier)) [μ.IsHaarMeasure]
      (V : Type z) [AddCommGroup V] [Module ℂ V],
    let M := B.flatten Q
    let N := B.flatten S
    ∀ (ρ : Representation ℂ (M.Levi D.Carrier) V), IsAdmissible ρ → ρ.IsIrreducible →
    ∀ (a : ρ.Equiv (ρ.comp (leviAut σ M).toMonoidHom)),
    let e := CuspidalSupport.leviConjugation M N w hw
    let ξ := twist (relativeLeviHalfModulus T B Q) ρ
    let ψ := twist (relativeLeviHalfModulus T B S) (ρ.comp e.symm.toMonoidHom)
    let I := smoothInduced (relParabolic D.Carrier B M) (ξ.comp (relProjection D.Carrier B M))
    let J := smoothInduced (relParabolic D.Carrier B N) (ψ.comp (relProjection D.Carrier B N))
    ∀ (b : ξ.Equiv (ξ.comp (leviAut σ M).toMonoidHom))
      (c : ψ.Equiv (ψ.comp (leviAut σ N).toMonoidHom)),
      (∀ x, b x = a x) → (∀ x, c x = a x) →
    ∀ (hI : IsAdmissible I) (hJ : IsAdmissible J),
      twistedDistribution μ I hI (relInducedSigmaIntertwiner σ B M ξ b).toLinearMap =
        twistedDistribution μ J hJ (relInducedSigmaIntertwiner σ B N ψ c).toLinearMap := by
  let _ := T.topology
  let _ := T.valuativeRel
  let _ := T.localField
  intro _ σ l hE n B Q S w hwB hw _ _ _ μ _ V _ _ M N ρ hρ hirr a e ξ ψ I J b c hb hc hI hJ
  classical
  obtain ⟨τ, rfl⟩ := ProductLeviMinimalIndex.exists_blockPermOf B hwB
  have hτ := conjugatesLevi_block_of_blockPermOf hw
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hL : B.length = 0 := Nat.le_zero.mp B.length_le
    obtain rfl : Q = S := funext fun i => absurd i.2 (by omega)
    have hsub : Subsingleton ((B.flatten Q).Levi D.Carrier) :=
      ⟨fun x y => funext fun k => absurd k.2 (by have := (B.flatten Q).length_le; omega)⟩
    have hψ : ρ.comp e.symm.toMonoidHom = ρ :=
      MonoidHom.ext fun m => congrArg ρ (Subsingleton.elim _ _)
    let f : ξ.Equiv ψ := equivOfRepresentationEq (by
      change twist (relativeLeviHalfModulus T B Q) ρ =
        twist (relativeLeviHalfModulus T B Q) (ρ.comp e.symm.toMonoidHom)
      rw [hψ])
    exact relInduced_twistedDistribution_congr σ B μ ξ ψ b c f
      (fun x => (hb x).trans (hc x).symm) hI hJ
  · obtain ⟨Dk, hD, ⟨e₀⟩⟩ := exists_sigmaStable_blockFactors T σ (B.flatten Q) hn
      (SmoothRep.of ρ hρ.1) hρ hirr ⟨a⟩
    let eB := B.flattenBlockEquiv Q
    let τ' : ∀ i (j : Fin (Q i).length),
        SmoothRep.{0,v,z} ℂ (GeneralLinear ((Q i).size j) D.Carrier) := fun i j =>
      ((B.flatten_size_flattenBlockEquiv Q ⟨i,j⟩).symm.symm ▸ Dk (eB ⟨i,j⟩) :
        SmoothRep.{0,v,z} ℂ (GeneralLinear ((Q i).size j) D.Carrier))
    have hτ' : ∀ i j, (τ' i j).IsAdmissible ∧ (τ' i j).IsIrreducible ∧
        IsSigmaStable σ ((Q i).size j) (τ' i j).representation := fun i j =>
      smoothRep_cast_prop T _ (fun k X => X.IsAdmissible ∧ X.IsIrreducible ∧
        IsSigmaStable σ k X.representation) (Dk (eB ⟨i,j⟩)) (hD _)
    let π (i : Fin B.length) (j : Fin (Q i).length) := (τ' i j).representation
    let A (i : Fin B.length) (j : Fin (Q i).length) : SigmaIntertwiner σ ((Q i).size j) (π i j) :=
      (hτ' i j).2.2.some
    let G : ((B.flatten Q).blockTensor fun k => (Dk k).representation).Equiv
        (flattenedLeviTensor B Q (fun i => (Q i).blockTensor (π i))) :=
      FiniteTensor.flattenedTensorRegroupEquiv D T B Q Dk
    let eρ : ρ.Equiv (flattenedLeviTensor B Q (fun i => (Q i).blockTensor (π i))) := e₀.trans G
    let L := flattenedLeviTensorIntertwiner σ B Q (fun i => (Q i).blockTensor (π i))
      (fun i => leviTensorIntertwiner σ (Q i) (A i))
    let θ := (leviAut σ (B.flatten Q)).toMonoidHom
    let A' := (eρ.trans L).trans (FiniteTensorFiltration.compCongr eρ.symm θ)
    let Mx : ρ.IntertwiningMap ρ := A'.symm.toIntertwiningMap.comp a.toIntertwiningMap
    obtain ⟨s, hs, _⟩ := admissibleSchur_scalarEndomorphism ρ hρ hirr Mx
    have he (x : V) : eρ (a x) = s • L (eρ x) := by
      have hx := congrArg (fun m : ρ.IntertwiningMap ρ => m x) hs
      change A'.symm (a x) = s • x at hx
      have hA := (A'.apply_symm_apply (a x)).symm.trans
        ((congrArg A' hx).trans (map_smul A'.toLinearEquiv s x))
      have he' (y : V) : eρ (A' y) = L (eρ y) := eρ.apply_symm_apply _
      calc
        eρ (a x) = eρ (s • A' x) := congrArg eρ hA
        _ = s • L (eρ x) :=
          (map_smul eρ.toLinearEquiv s (A' x)).trans (congrArg (s • ·) (he' x))
    exact relInduced_twistedDistribution_eq_of_tensorFactors σ B Q S hDensity l hE τ hτ hw
      (relativeLeviHalfModulus T B Q) (relativeLeviHalfModulus T B S)
      (relativeLeviHalfModulus_eq_prod_ofInstances T B Q)
      (relativeLeviHalfModulus_eq_prod_ofInstances T B S)
      ρ a π (fun i j => (hτ' i j).1) (fun i j => (hτ' i j).2.1) A eρ s he μ b c hb hc hI hJ

end Langlands.BaseChange.TwistedLeviPaleyWiener
