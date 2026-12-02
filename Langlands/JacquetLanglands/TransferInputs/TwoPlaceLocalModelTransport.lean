import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.JacquetLanglands.LocalGroupChange
import Langlands.JacquetLanglands.RegularPairChange
import Langlands.JacquetLanglands.TransferInputs.TwoPlaceReduction

/-! # Transport of the first place in a two-place character identity -/

noncomputable section

namespace Langlands.JacquetLanglands

universe u v uV uW

section Local

variable {F D : Type u} {E C : Type v}
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D]
  [DivisionRing C] [Algebra E C] [FiniteDimensional E C] [Algebra.IsCentral E C]
  [TopologicalSpace C] [IsModuleTopology E C]

/-- A continuous ring equivalence induces a continuous equivalence of unit groups. -/
def divisionUnitsRingEquiv (a : D ≃+* C) (ha : Continuous a) (ha' : Continuous a.symm) :
    Dˣ ≃ₜ* Cˣ :=
  { Units.mapEquiv a.toMulEquiv with
    continuous_toFun := ha.units_map _
    continuous_invFun := ha'.units_map _ }

@[simp] theorem divisionUnitsRingEquiv_apply (a : D ≃+* C) (ha : Continuous a)
    (ha' : Continuous a.symm) (g : Dˣ) :
    divisionUnitsRingEquiv a ha ha' g = Units.map a.toMonoidHom g := rfl

set_option maxHeartbeats 2400000 in
/-- A two-place identity computed with small carriers transports to any isomorphic model
of the first place and to any allowed first-place carrier universes. -/
theorem HasTwoPlaceCharacterIdentity.of_localModel {n : ℕ}
    (e : F ≃+* E) (a : D ≃+* C) (he : Continuous e) (he' : Continuous e.symm)
    (ha : Continuous a) (ha' : Continuous a.symm)
    (hscalar : ∀ z : F, a (algebraMap F D z) = algebraMap E C (e z))
    {B : SmoothRep.{0, u, uW} ℂ Dˣ} {B₀ : SmoothRep.{0, v, 0} ℂ Cˣ}
    (eB : Representation.Equiv (B₀.representation.comp (Units.map a.toMonoidHom)) B.representation)
    (h : HasTwoPlaceCharacterIdentity.{v, 0, 0} (F := E) n B₀) :
    HasTwoPlaceCharacterIdentity.{u, uV, uW} (F := F) n B := by
  have := generalLinear_t2Space F n
  have := generalLinear_locallyCompactSpace F n
  have := generalLinear_totallyDisconnectedSpace F n
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  have := generalLinear_t2Space E n
  have := generalLinear_locallyCompactSpace E n
  have := generalLinear_totallyDisconnectedSpace E n
  have := units_isTopologicalGroup E C
  have := units_t2Space E C
  have := units_locallyCompactSpace E C
  have := units_totallyDisconnectedSpace E C
  let := LocalFieldTopology.generalLinear_secondCountableTopology F n
  let := divisionUnits_secondCountableTopology F D
  let eG : GeneralLinear n F ≃ₜ* GeneralLinear n E := BaseChange.generalLinearRingEquiv e he he'
  let eD : Dˣ ≃ₜ* Cˣ := divisionUnitsRingEquiv a ha ha'
  obtain ⟨F₂, _, _, _, _, _, D₂, _, _, _, _, _, _, hn₂, π₁, π₂, h₁, h₂, Q, _, τ, hτ, K, _, σ,
    hσ, m, q₀, k₀, hirr₁, hirr₂, hτirr, hσirr, hτne, hσne, hm, ⟨eτ₀⟩, eσ₀, hid⟩ := h
  have := generalLinear_t2Space F₂ n
  have := generalLinear_locallyCompactSpace F₂ n
  have := generalLinear_totallyDisconnectedSpace F₂ n
  have := units_isTopologicalGroup F₂ D₂
  have := units_t2Space F₂ D₂
  have := units_locallyCompactSpace F₂ D₂
  have := units_totallyDisconnectedSpace F₂ D₂
  let π₁p := π₁.pullback eG
  have hpirr : π₁p.representation.IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ eG).2 hirr₁
  obtain ⟨π, hπ, ⟨ep⟩⟩ := exists_irreducible_smoothRep_equiv_of_separable.{u, 0, uV} π₁p hpirr
  let τp (q : Q) := (τ q).pullback eD
  have htIrr (q : Q) : (τp q).representation.IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ eD).2 (hτirr q)
  choose τN htN etN using fun q : Q =>
    exists_irreducible_smoothRep_equiv_of_separable.{u, 0, uW} (τp q) (htIrr q)
  let et (q : Q) := (etN q).some
  have hπp : IsSquareIntegrable π₁p.representation := h₁.comp_equiv eG
  have hπsq : IsSquareIntegrable π.representation := (isSquareIntegrable_iff_of_equiv ep).1 hπp
  have htpa (q : Q) : IsAdmissible (τp q).representation :=
    isAdmissible_comp_continuousMulEquiv _ eD (hτ q)
  have hta (q : Q) : IsAdmissible (τN q).representation := isAdmissible_of_equiv (et q) (htpa q)
  have epB : (τp q₀).representation.Equiv B.representation :=
    (SmoothRep.pullbackEquiv eD eτ₀).trans eB
  refine ⟨F₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    D₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hn₂, π, π₂, hπsq, h₂, Q, inferInstance, τN, hta, K, inferInstance, σ, hσ, m, q₀, k₀,
    hπ, hirr₂, htN, hσirr, ?_, hσne, hm, ⟨(et q₀).symm.trans epB⟩, eσ₀, ?_⟩
  · intro i j hij ⟨eij⟩
    apply hτne hij
    let epij := (et i).trans (eij.trans (et j).symm)
    refine ⟨Representation.Equiv.mk epij.toLinearEquiv (fun z => ?_)⟩
    obtain ⟨x, rfl⟩ := eD.surjective z
    exact epij.toIntertwiningMap.isIntertwining' x
  · intro x x' y y' hx hy
    have hxe : Corresponds E C (eG x) (eD x') := Corresponds.map_ringEquiv e a hscalar hx
    obtain ⟨α, β, c, d, hα, hβ, hc, hd, hab⟩ := hid (eG x) (eD x') y y' hxe hy
    have hπval : HasCharacterValue π₁p.representation hπp.isAdmissible x α := hα.comp_equiv eG
    have htval (q : Q) : HasCharacterValue (τp q).representation (htpa q) x' (c q) :=
      (hc q).comp_equiv eD
    refine ⟨α, β, c, d, ?_, hβ, ?_, hd, hab⟩
    · exact (hasCharacterValue_iff_of_equivariant _ _ _ _ ep.toLinearEquiv
        (fun g v => LinearMap.congr_fun (ep.toIntertwiningMap.isIntertwining' g) v) _ _).1 hπval
    · intro q
      exact (hasCharacterValue_iff_of_equivariant _ _ _ _ (et q).toLinearEquiv
        (fun g v => LinearMap.congr_fun ((et q).toIntertwiningMap.isIntertwining' g) v) _ _).1 (htval q)

end Local

end Langlands.JacquetLanglands
