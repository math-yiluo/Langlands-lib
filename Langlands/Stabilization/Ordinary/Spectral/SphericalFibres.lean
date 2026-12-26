import Langlands.Stabilization.Ordinary.Spectral.CommonCoefficient
import Langlands.Stabilization.Ordinary.Spectral.GroupedInduction
import Langlands.Global.AdelicSubgroupUnimodularityProof

/-! Finiteness of the spherical outside fibre of a local inducing class. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral

universe w u v z

variable {F : Type} [Field F] [NumberField F]

section Component

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {D : DiscreteComponent.{w} F G} {t : ℝ} {L : D.A.Level}
    (P : D.LocalLabels t L) (ρ : P.disc)

local notation "H" => normOneSubgroup F G

/-- Copies of one local model in the outside fixed spaces. Equivariance
is needed only for elements supported in the level and of height zero. -/
structure FibreModel where
  copy : ∀ σ : P.Fibre ρ, ρ.val.val.model.P.space →ₗᵢ[ℂ] σ.val.val.val.model.P.space
  fixed : ∀ (σ : P.Fibre ρ) (k : L.K) p, σ.val.val.val.model.act (L.outsideInclusion k) (copy σ p) = copy σ p
  equivariant : ∀ (σ : P.Fibre ρ) (x : L.Domain) (g : H), ofPlaces F G L.V x.val = g.val →
    ∀ p, σ.val.val.val.model.act g (copy σ p) = copy σ (ρ.val.val.model.act x p)

namespace FibreModel

def subgroup : OpenSubgroup (AdelicGroupPoints F G) where
  toSubgroup := L.K.comap
    ((MonoidHom.snd _ _).comp (placesDecomposition F G L.V).symm.toMonoidHom)
  isOpen' := L.isOpen.preimage
    (continuous_snd.comp (placesDecomposition F G L.V).symm.continuous)

include P in
theorem infinite_mem (k : D.A.D.K) : ofInfinite F G k.val ∈ subgroup (L := L) := by
  change awayPart F G L.V (ofInfinite F G k.val) ∈ L.K
  apply (P.level _).mpr
  intro v hv
  rw [atPlace_awayPart_of_notMem F G L.V (mt (P.places v).mpr hv), atPlace_inr_ofInfinite]
  exact (P.U.K v).one_mem

def global : P.Fibre ρ ↪ UnitaryClass.{0,0} H where
  toFun σ := σ.val.val.val
  inj' _ _ h := Subtype.ext (Subtype.ext (Subtype.ext h))

theorem nonempty : Nonempty (P.Fibre ρ) := by
  obtain ⟨σ, hσ⟩ := ρ.property
  exact ⟨σ, show P.loc σ = ρ from Subtype.ext hσ⟩

variable {P ρ} (T : FibreModel P ρ)

/-- At a point of the open subgroup the outside part can be removed
before applying the local intertwining relation. -/
theorem action (g : H) (hg : g.val ∈ subgroup (L := L)) :
    ∃ x : L.Domain, ∀ (σ : P.Fibre ρ) p, σ.val.val.val.model.act g (T.copy σ p) =
      T.copy σ (ρ.val.val.model.act x p) := by
  let k : L.K := ⟨awayPart F G L.V g.val, hg⟩
  let a := g * (L.outsideInclusion k)⁻¹
  have he : ofPlaces F G L.V (atPlaces F G L.V g.val) = a.val := by
    change _ = g.val * ((ofPlaces F G L.V (atPlaces F G L.V g.val))⁻¹ * g.val)⁻¹
    rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  have hm : atPlaces F G L.V g.val ∈ CentralFibre.localDomain L.V D.A.Z := by
    change ofPlaces F G L.V (atPlaces F G L.V g.val) ∈ CentralFibre.domain D.A.Z
    rw [he]
    exact (CentralFibre.ofNormOne D.A.Z a).property
  let x : L.Domain := ⟨_, hm⟩
  refine ⟨x, fun σ p => ?_⟩
  have h : g = a * L.outsideInclusion k := by simp [a]
  rw [h, UnitaryModel.act_mul, T.fixed, T.equivariant σ x a he]

def vector (σ : P.Fibre ρ) := T.copy σ ρ.val.val.model.P.point

def coeff (σ : P.Fibre ρ) (g : H) : ℂ :=
  inner ℂ (T.vector σ) (σ.val.val.val.model.act g (T.vector σ))

theorem coeff_eq (σ τ : P.Fibre ρ) (g : H) (hg : g.val ∈ subgroup (L := L)) :
    T.coeff σ g = T.coeff τ g := by
  obtain ⟨x, hx⟩ := T.action g hg
  simp only [coeff, vector, hx, LinearIsometry.inner_map_map]

def common :
    CommonCoefficient (subgroup (L := L)) (Set.range (global P ρ)) where
  value := T.coeff (nonempty P ρ).some
  continuous := continuous_const.inner (continuous_induced_rng.2
    ((nonempty P ρ).some.val.val.val.model.continuous _))
  one := by
    let σ := (nonempty P ρ).some
    have he : σ.val.val.val.model.act 1 (T.vector σ) = T.vector σ :=
      Subtype.ext (by simp [UnitaryModel.act])
    change T.coeff σ 1 = _
    rw [coeff, he, inner_self_eq_norm_sq_to_K, vector, LinearIsometry.norm_map,
      ρ.val.val.model.P.norm_point]
    simp
  realizes := by
    rintro _ ⟨σ, rfl⟩
    exact ⟨T.vector σ, T.coeff_eq σ _⟩

include T in
theorem finite (hf : D.FiniteProfiles t) : Finite (P.Fibre ρ) := by
  have h := T.common.finite D.data.induction.hsmooth D t (infinite_mem P)
    (by rintro _ ⟨σ, rfl⟩; exact σ.val.val.property) hf
  exact Set.finite_range_iff (global P ρ).injective |>.mp h

end FibreModel
end Component

open LeviInputs.Level InducingSum
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

namespace GroupedInduction

variable {S : LeviSystem F} {B : LeviInputs S} {L : B.Level}
    [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
    {t : ℝ} {C : GlobalLabels.{w} P t} (D : OutsideData C) (N : S.Levi) (π : L.Rep N)
    [Finite (P.Occurrence N π)]
    (models : ∀ M < N, ∀ ρ : P.disc M, FibreModel (C.labels M) (C.classes M ρ))
    (profiles : ∀ M < N, (C.component M).FiniteProfiles t)

include models profiles

theorem absolute : (proper D N π).Absolute := by
  have : Finite (proper D N π).Occ :=
    inferInstanceAs (Finite ↥((diagonalSet P N π)ᶜ : Set _))
  apply (proper D N π).absolute_of_finite
  intro x
  have h : x.val.source < N := lt_of_le_of_ne x.val.le x.property
  have : Finite ((proper D N π).Outside x) :=
    (models _ h x.val.rho).finite (profiles _ h)
  let _ := Fintype.ofFinite ((proper D N π).Outside x)
  exact (hasSum_fintype _).summable

theorem compare_of_models (Y : GroupedInduction.{u,v,z})
    {X : Type*} {d : X → ℂ} (hd : DiagonalMatch C N π d)
    {T : (proper D N π).Inclusion Y.occurrences} (h : T.Discrete)
    {a : ℂ} (he : a - ∑' σ, d σ = Y.expansion) :
    a = spectralCoefficient D N π :=
  Y.compare D N π hd h (absolute D N π models profiles) he

end GroupedInduction
end Langlands.Stabilization.Ordinary.Spectral
