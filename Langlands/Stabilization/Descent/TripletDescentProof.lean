import Langlands.Stabilization.Descent.TripletDescent
import Langlands.Stabilization.Descent.TripletSumProof
import Langlands.Stabilization.Descent.LeviParameterSumProof

/-! # Changing representatives in the three triplet sums -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.Data Endoscopy.Parameter

namespace LeviSeries

private theorem components {U V : Type*} [Group U] [Group V] [TopologicalSpace U]
    [TopologicalSpace V] [IsTopologicalGroup U] [IsTopologicalGroup V] (e : U ≃ₜ* V) :
    componentOrder U = componentOrder V := by
  have h : Subgroup.connectedComponentOfOne U =
      (Subgroup.connectedComponentOfOne V).comap (e.toMulEquiv : U →* V) := by
    ext z
    change z ∈ connectedComponent (1 : U) ↔ e z ∈ connectedComponent (1 : V)
    constructor
    · intro hz
      simpa only [map_one] using (map_continuous e).mapsTo_connectedComponent 1 hz
    · intro hz
      simpa only [map_one, e.symm_apply_apply] using
        (map_continuous e.symm).mapsTo_connectedComponent 1 hz
  rw [componentOrder, h, Subgroup.index_comap_of_surjective _ e.surjective, componentOrder]

private def moving {U : Type*} [AddCommGroup U] [Module ℚ U] (d : U →ₗ[ℚ] U) :
    (U ⧸ d.ker) →ₗ[ℚ] (U ⧸ d.ker) :=
  d.ker.mapQ d.ker d (by
    intro x hx
    change d (d x) = 0
    rw [show d x = 0 from hx, map_zero])

private theorem determinant {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℚ U] [Module ℚ V] (u : U →ₗ[ℚ] U) (v : V →ₗ[ℚ] V)
    (e : U ≃ₗ[ℚ] V) (h : ∀ x, e (u x) = v (e x)) :
    LinearMap.det (moving u) = LinearMap.det (moving v) := by
  have hk : u.ker.map e.toLinearMap = v.ker := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [LinearMap.mem_ker, ← h, LinearEquiv.map_eq_zero_iff]
    constructor
    · rintro ⟨z, hz, he⟩
      exact e.injective he ▸ (show u z = 0 from hz)
    · exact fun hx => ⟨x, hx, rfl⟩
  let a := Submodule.Quotient.equiv _ _ e hk
  have ha (x : U ⧸ u.ker) : a (moving u x) = moving v (a x) := by
    obtain ⟨x, rfl⟩ := u.ker.mkQ_surjective x
    exact congrArg v.ker.mkQ (h x)
  rw [← LinearMap.det_conj (moving u) a]
  congr 1
  apply LinearMap.ext
  intro y
  change a (moving u (a.symm y)) = moving v y
  rw [ha, LinearEquiv.apply_symm_apply]

private theorem twist {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {θ : X ≃ₗ[ℤ] X} {σ : Y ≃ₗ[ℤ] Y} (f : X ≃ₗ[ℤ] Y) (h : ∀ x, f (θ x) = σ (f x)) :
    quotientDet ℚ θ = quotientDet ℚ σ := by
  have eq : f.toLinearMap.comp (1 - θ.toLinearMap) = (1 - σ.toLinearMap).comp f.toLinearMap := by
    apply LinearMap.ext
    intro x
    change f (x - θ x) = f x - σ (f x)
    rw [map_sub, h]
  have eq' := congrArg (LinearMap.baseChange ℚ) eq
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at eq'
  exact congrArg (fun a : ℚ => |a|) (determinant ((1 - θ.toLinearMap).baseChange ℚ)
    ((1 - σ.toLinearMap).baseChange ℚ) (LinearEquiv.baseChange ℤ ℚ X Y f)
    (fun x => DFunLike.congr_fun eq' x))

variable {F : Type} [Field F] [NumberField F] {W : Type*} [Group W] [TopologicalSpace W]
  {s : LeviSeries F W} {y : s.Parameter} {d : TripletBlock F W}

private theorem transportLevi (t : s.Transport y d) : mwCoefficient s.B = mwCoefficient d.B := by
  have hj : j s.B = j d.B := twist t.v t.leviTwist
  have hk : k s.B = k d.B := by
    unfold k CentreModel.kernelOrder
    rw [Nat.card_congr t.kernelH, Nat.card_congr t.kernelG]
  have hd : delta s.E = delta d.E := by
    unfold delta
    rw [components t.fixed, components t.endoscopic, components t.intersection]
  unfold mwCoefficient
  rw [hj, hk, hd, components t.aut]

private theorem transportPrime (t : s.Transport y d) :
    iPrimeLevi (s.family.A y) s.B = iPrimeLevi d.A d.B := by
  have hj : j s.B = j d.B := twist t.v t.leviTwist
  have hi : j (s.family.A y) = j d.A := twist t.u t.ambientTwist
  have hg : barredCentreOrder (s.D y) = barredCentreOrder d.D := by
    unfold barredCentreOrder
    rw [← Subgroup.relIndex_map_map_of_injective _ _ t.inj, t.G, t.H]
  have hh : barredCentreOrder s.E = barredCentreOrder d.E := by
    unfold barredCentreOrder
    rw [← Subgroup.relIndex_map_map_of_injective _ _ t.injLevi, t.leviG, t.leviH]
  unfold iPrimeLevi iLevi
  rw [ite_eq_left (s.family.A y).elliptic, ite_eq_left d.A.elliptic, hi, hj, hg, hh]

private theorem transportWeight (t : s.Transport y d) :
    d.secondWeight = s.weight * iPrimeLevi (s.family.A y) s.B := by
  unfold TripletBlock.secondWeight weight
  rw [transportLevi t, transportPrime t,
    ← Subgroup.relIndex_map_map_of_injective (s.R.dual.map s.family.ι) s.N t.inj, t.M, t.N]
  ring

private theorem compare (s : LeviSeries F W) :
    Finite s.Parameter ∧ Finite s.Fixed ∧ ∀ f, s.primed f = s.unprimed f := by
  obtain ⟨hs, ht, _, h⟩ := leviParameterSum s.B s.ρ s.e s.i s.injective s.equivariant
    s.permuted s.θ s.intertwines s.S s.D s.family
  exact ⟨hs, ht, fun f => congrArg ((s.weight : ℂ) * ·) (h f)⟩

end LeviSeries

private theorem sumSigma {K : Type*} {Y : K → Type*} [Finite K] [∀ k, Finite (Y k)]
    (f : (Σ k, Y k) → ℂ) :
    ∑ᶠ a, f a = ∑ᶠ k, ∑ᶠ y : Y k, f ⟨k, y⟩ := by
  let := Fintype.ofFinite K
  let : ∀ k, Fintype (Y k) := fun k => Fintype.ofFinite (Y k)
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sigma]

universe u v w x y

/-- The three sums of VI.6.5 using the Levi coefficient proposition of VI.6.2. -/
theorem tripletDescent : TripletDescentStatement.{u,v,w,x,y} := by
  intro F _ _ W _ _ O I K _ _ d s p q Y r ho ht
  obtain ⟨hi, hj, _, h⟩ := tripletSum d p q r ho
  have : ∀ k, Finite (s k).Parameter := fun k => (LeviSeries.compare (s k)).1
  have : ∀ k, Finite (s k).Fixed := fun k => (LeviSeries.compare (s k)).2.1
  refine ⟨hi, hj, inferInstance, ?_⟩
  intro f first second third
  constructor
  · refine (h f).trans ?_
    rw [sumSigma]
    apply finsum_congr
    intro k
    rw [LeviSeries.primed, mul_finsum]
    apply finsum_congr
    intro z
    obtain ⟨t⟩ := ht k z
    rw [LeviSeries.transportWeight t, Rat.cast_mul, mul_assoc]
  · exact finsum_congr fun k => (LeviSeries.compare (s k)).2.2 (fun z => f (q ⟨k, z⟩))

end Langlands.Stabilization.Descent
