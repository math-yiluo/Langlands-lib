import Langlands.BushnellKutzko.PositiveDepthTypeIntertwiningDimensionStatement
import Langlands.BushnellKutzko.LevelZeroIntertwiningDimension
import Langlands.BushnellKutzko.IntertwiningSpaceTransport
import Langlands.BushnellKutzko.BetaExtensionTwistProof
import Langlands.BushnellKutzko.RelativeCuspidalLayer
import Langlands.Correspondence.HenniartUnramified.Extension
import Langlands.Representation.Filtration.CentralEigenspaceSplitting

/-! # Intertwining spaces of a simple type of kind (a) at elements of `B_β^×` have dimension at
most one: proof -/

noncomputable section

open ValuativeRel IsLocalRing
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uF uV uW uρ

section Relative

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "G" => (Module.End F V)ˣ

set_option maxHeartbeats 1600000 in
/-- **The inflated cuspidal representation of `U(𝔅_β)`.** For a simple stratum with
`E = F[β]`, a layer reduction `φ` of `U(𝔅_β)` along the `𝔬_E`-lattice chain of period `e`, and
an irreducible cuspidal representation `σ₀` of `GL_f(k_E)`: `φ` is surjective, and the
intertwining space of `(σ₀ ⊗ ⋯ ⊗ σ₀) ∘ φ` at every element of `B_β^×` has dimension at most
one. -/
theorem relativeLevelZeroIntertwining (S : Stratum 𝒪[F] F V) (hS : S.IsSimple) :
    letI := hS.1.1.fst.toField
    haveI : FiniteDimensional F (elementAlgebra S.b) :=
      S.chain.finiteDimensional_subfield (elementAlgebra S.b)
    haveI := subfieldIntegers_isDiscreteValuationRing F (elementAlgebra S.b)
    let E := elementAlgebra S.b
    let C := S.chain.subfieldChain E hS.1.1.snd
    let U := relativeUnitFiltration S.chain S.b 0
    let kE := ResidueField (subfieldIntegers F E)
    ∀ (e f : ℕ), e = C.period →
    ∀ {W : Type uW} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ₀ : Representation ℂ (GeneralLinear f kE) W), σ₀.IsIrreducible →
      FiniteGeneralLinear.IsCuspidal σ₀ →
    ∀ (b : ∀ i : Fin e, Module.Basis (Fin f) kE (C.Layer ((i : ℕ) : ℤ)))
      (φ : U →* (Fin e → GeneralLinear f kE)),
      IsLayerReduction C U (fun _ hu i _ hv => S.chain.apply_mem_lattice_of_mem_unitFiltration
        hu.2 i hv) b φ →
      Function.Surjective φ ∧
      ∀ y ∈ centralizerUnitGroup S.b,
        Module.finrank ℂ (intertwiningSpace ((tensorPowerRepresentation σ₀ e).comp φ)
          ((tensorPowerRepresentation σ₀ e).comp φ) y) ≤ 1 := by
  intro E C U kE e f he W _ _ _ σ₀ hirr hc b φ hφ
  let : Field E := hS.1.1.fst.toField
  let : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
  let : IsDiscreteValuationRing (subfieldIntegers F E) :=
    subfieldIntegers_isDiscreteValuationRing F E
  let : IsFractionRing (subfieldIntegers F E) E := subfieldIntegers_isFractionRing F E
  let ι := centralizerUnitsRestrictScalars (V := V) S.b
  have hι := centralizerUnitsRestrictScalars_injective (V := V) S.b
  have hRange : ι.range = centralizerUnitGroup S.b := centralizerUnitsRestrictScalars_range S.b
  have hOrder (x : Module.End E V) : x ∈ C.order ↔ x.restrictScalars F ∈ S.chain.order := by
    exact ⟨fun hx => S.chain.mem_order.2 fun i w hw => C.mem_order.1 hx i w hw,
      fun hx => C.mem_order.2 fun i w hw => S.chain.mem_order.1 hx i w hw⟩
  have hUnit (x : (Module.End E V)ˣ) : ι x ∈ U ↔ x ∈ C.unitFiltration 0 := by
    have hcomm : ι x ∈ centralizerUnitGroup S.b := hRange ▸ ⟨x, rfl⟩
    constructor
    · intro hx
      obtain ⟨hx₁, hx₂⟩ := S.chain.mem_unitFiltration_zero.1 hx.2
      exact C.mem_unitFiltration_zero.2 ⟨(hOrder x.val).2 hx₁, (hOrder x.inv).2 hx₂⟩
    · intro hx
      obtain ⟨hx₁, hx₂⟩ := C.mem_unitFiltration_zero.1 hx
      exact ⟨hcomm, S.chain.mem_unitFiltration_zero.2
        ⟨(hOrder x.val).1 hx₁, (hOrder x.inv).1 hx₂⟩⟩
  have hMap : (C.unitFiltration 0).map ι = U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hUnit y).2 hy
    · intro hx
      have hx' : x ∈ ι.range := hRange.symm ▸ hx.1
      obtain ⟨y, rfl⟩ := hx'
      exact ⟨y, (hUnit y).1 hx, rfl⟩
  let eU := ((C.unitFiltration 0).equivMapOfInjective ι hι).trans (MulEquiv.subgroupCongr hMap)
  have hcoe (u : C.unitFiltration 0) : (eU u : G) = ι (u : (Module.End E V)ˣ) := rfl
  let φE := φ.comp eU.toMonoidHom
  have hφE : IsLayerReduction C (C.unitFiltration 0)
      (fun _ hu i _ hv => C.apply_mem_lattice_of_mem_unitFiltration hu i hv) b φE := by
    intro u i v hv
    exact hφ (eU u) i v hv
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  refine ⟨?_, ?_⟩
  · intro m
    obtain ⟨w, hw, -, hν, -⟩ := RelativeSplitting.exists_adaptedBasis S.chain hS.1.1.snd hπ
      S.chain hS.1.1.snd he b
    obtain ⟨u, -, -, hu⟩ := RelativeSplitting.exists_layerReduction_eq S.chain hS.1.1.snd hπ hw
      he hν S.chain hS.1.1.snd hw (fun i a c => by rw [hν, hν]) hφE m
    exact ⟨eU u, hu⟩
  · intro y hy
    have hy' : y ∈ ι.range := hRange.symm ▸ hy
    obtain ⟨y', rfl⟩ := hy'
    have h1 := (intertwiningSpaceTransport ι hι eU hcoe
      ((tensorPowerRepresentation σ₀ e).comp φ) y').finrank_eq
    rw [← h1]
    exact LevelZeroIntertwining.finrank_intertwiningSpace_le_one S.chain hS.1.1.snd he hφE σ₀
      hirr hc y'

set_option maxHeartbeats 1600000 in
/-- **BK93 (5.6.15) with (5.3.2)(ii), in `Aut_F(V)`.** For a pair `(J, ρ)` exhibited as a
simple type by data of kind (a), the intertwining space of `ρ` at every element of `B_β^×` has
dimension at most one. -/
theorem simpleTypeData_finrank_intertwiningSpace_le_one {W : Type uρ} [AddCommGroup W]
    [Module ℂ W] (ψF : AddChar F ℂ) (S : Stratum 𝒪[F] F V) (q : S.DefiningSequenceChoice)
    (e : ℕ) {J : Subgroup G} (ρ : Representation ℂ J W) (h : IsSimpleTypeData ψF S q e ρ) :
    ∀ y ∈ centralizerUnitGroup S.b,
      Module.finrank ℂ (intertwiningSpace ρ ρ y) ≤ 1 := by
  obtain ⟨hψ, hr, _, hS, hp, θ, hθ, dη, η, hη, dκ, κ, hκ, f, d, σ₀, hσ₀, hc,
    b, φ, hφ, dσ, σ, _, hσtriv, ⟨hσeq⟩, hpair⟩ := h
  let E := elementAlgebra S.b
  let : Field E := hS.1.1.fst.toField
  let : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
  let : IsDiscreteValuationRing (subfieldIntegers F E) :=
    subfieldIntegers_isDiscreteValuationRing F E
  obtain ⟨hSurj, hDim⟩ := relativeLevelZeroIntertwining S hS e f hp σ₀ hσ₀ hc b φ hφ
  let incl := Subgroup.inclusion (relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail)
  have hτirr : Representation.IsIrreducible ((tensorPowerRepresentation σ₀ e).comp φ) :=
    Induction.isIrreducible_comp_of_surjective _ _ hSurj
      (LevelZeroIntertwining.isIrreducible_tensorPower σ₀ hσ₀ e)
  have hI' : Representation.IsIrreducible (σ.comp incl) :=
    (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv hσeq).2 hτirr
  have hσIrr : σ.IsIrreducible :=
    FiniteRepresentation.SplitDegree.isIrreducible_of_comp σ incl hI'
  obtain ⟨_, hTw, _⟩ := betaExtensionTwist F V ψF hψ S hr hS q θ hθ _ η hη _ κ hκ _ σ hσIrr
    hσtriv
  obtain ⟨rfl, ⟨ep⟩⟩ := hpair
  have hρ : ρ.comp (MulEquiv.subgroupCongr
      (rfl : simpleJ S.chain S.n S.b q.tail = simpleJ S.chain S.n S.b q.tail)).symm.toMonoidHom =
      ρ := by
    ext j : 1
    rfl
  rw [hρ] at ep
  intro y hy
  have hinj : Function.Injective
      (intertwiningSpaceRestrict (relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail)
        σ y) := by
    intro a c hac
    have h1 := congrArg
      (fun T : intertwiningSpace (σ.comp incl) (σ.comp incl) y => T.toLinearMap) hac
    exact Representation.IntertwiningMap.ext h1
  calc Module.finrank ℂ (intertwiningSpace ρ ρ y)
      = Module.finrank ℂ (intertwiningSpace (κ.tprod σ) (κ.tprod σ) y) :=
        (intertwiningSpaceCongr ep y).finrank_eq
    _ = Module.finrank ℂ (intertwiningSpace σ σ y) := hTw y hy
    _ ≤ Module.finrank ℂ (intertwiningSpace (σ.comp incl) (σ.comp incl) y) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = Module.finrank ℂ (intertwiningSpace ((tensorPowerRepresentation σ₀ e).comp φ)
          ((tensorPowerRepresentation σ₀ e).comp φ) y) :=
        (intertwiningSpaceCongr hσeq y).finrank_eq
    _ ≤ 1 := hDim y hy

end Relative

/-- **BK93 (5.6.15), with (5.3.2)(ii), (5.5.4) and (5.5.5).** The intertwining spaces of a
simple type of kind (a) in `GL_n(F)` at elements of `B_β^×` have dimension at most one. -/
theorem positiveDepthTypeIntertwiningDimension :
    PositiveDepthTypeIntertwiningDimensionStatement.{uF, uρ} := by
  intro F _ _ _ _ n _ ψF J ρ S q e h y hy
  have h1 := simpleTypeData_finrank_intertwiningSpace_le_one ψF S q e (glRepresentationToAut ρ) h
    (Matrix.GeneralLinearGroup.toLin y) hy
  have hcoe : ∀ j : J, ((glSubgroupToAutEquiv J j : glSubgroupToAut J) :
      (Module.End F (Fin n → F))ˣ) = Matrix.GeneralLinearGroup.toLin (j : GeneralLinear n F) :=
    fun _ => rfl
  have h2 := (intertwiningSpaceTransport
    (Matrix.GeneralLinearGroup.toLin : GeneralLinear n F ≃* (Module.End F (Fin n → F))ˣ).toMonoidHom
    (Matrix.GeneralLinearGroup.toLin : GeneralLinear n F ≃* (Module.End F (Fin n → F))ˣ).injective
    (glSubgroupToAutEquiv J) hcoe (glRepresentationToAut ρ) y).finrank_eq
  have hcomp : (glRepresentationToAut ρ).comp (glSubgroupToAutEquiv J).toMonoidHom =
      ρ.representation := by
    ext j : 1
    exact glRepresentationToAut_apply ρ j
  rw [hcomp] at h2
  rw [h2]
  exact h1

end Langlands.BushnellKutzko
