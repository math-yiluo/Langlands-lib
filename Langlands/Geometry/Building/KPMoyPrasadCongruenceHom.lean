import Langlands.Geometry.Building.KPMoyPrasadUnramifiedModelProof
import Langlands.GroupScheme.IntegralModel.CongruenceLieTruncation

/-! # The Moy–Prasad homomorphism in the integer-shift range -/

noncomputable section

universe u v u' v'

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- A homomorphism from a depth subgroup to a quotient of depth lattices. -/
abbrev MoyPrasadHom {Γ : Type u} {V : Type v} [Group Γ] [AddCommGroup V]
    (J : Subgroup Γ) (L L' : AddSubgroup V) :=
  J →* Multiplicative (L ⧸ L'.addSubgroupOf L)

/-- The square on representatives for a point map `f` and a differential `d`.
Membership and transport of the two depth subgroups and lattices are stated separately. -/
def MoyPrasadHom.Commutes
    {Γ : Type u} {Γ' : Type u'} {V : Type v} {V' : Type v'}
    [Group Γ] [Group Γ'] [AddCommGroup V] [AddCommGroup V']
    {J : Subgroup Γ} {J' : Subgroup Γ'} {Lr Ls : AddSubgroup V} {Lr' Ls' : AddSubgroup V'}
    (f : Γ →* Γ') (d : V →+ V')
    (φ : MoyPrasadHom J Lr Ls) (φ' : MoyPrasadHom J' Lr' Ls') : Prop :=
  ∀ (g : J) (g' : J'), (g' : Γ') = f g →
    ∀ (X : Lr) (Y : Lr'), (Y : V') = d X →
      φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
        φ' g' = Multiplicative.ofAdd (QuotientAddGroup.mk Y)

/-- The depth condition in alternative (2) of KP §13.5. -/
def MoyPrasadCongruenceRange (r s : ℝ≥0) : Prop :=
  ∃ (r₀ : ℝ≥0) (n : ℕ), r₀ < 1 ∧ 0 < n ∧ r = r₀ + n ∧ s ≤ r₀ + 2 * n

/-- Express the truncated Proposition A.5.19 homomorphism with the depth subgroup and
depth lattices as its domain and quotient target. -/
def MoyPrasadHom.ofTruncatedCongruenceLieHom
    {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    {N M : IntegralModel R K H} (hN : N.IsSmooth) {n m : ℕ+} (hnm : n ≤ m)
    (hm : (m : ℕ) ≤ 2 * (n : ℕ)) (hL : N.lieLatticeAt m ≤ M.lieLatticeAt n)
    {J : Subgroup (rationalPoints H)} {Lr Ls : Submodule R (GenericLie R H)}
    (hJ : J = N.congruenceSubgroupAt n)
    (hr : Lr = N.lieLatticeAt n) (hs : Ls = M.lieLatticeAt n) :
    MoyPrasadHom J Lr.toAddSubgroup Ls.toAddSubgroup := by
  subst J
  subst Lr
  subst Ls
  exact IntegralModel.truncatedCongruenceLieHom hN hnm hm hL

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

/-- A smooth integral model with integral points equal to the depth subgroup at `x`. -/
structure MoyPrasadDepthModel (t : ℝ≥0) where
  model : IntegralModel O K H
  smooth : model.IsSmooth
  points_eq : model.integralPoints = B.minimalCongruentMoyPrasad hT x t

/-- A smooth depth model chosen using KP Theorem 8.5.2. -/
def moyPrasadDepthModel (t : ℝ≥0) : B.MoyPrasadDepthModel hT x t :=
  let e := unramifiedMoyPrasadModel F H B hT x t
  ⟨e.choose, e.choose_spec.1, e.choose_spec.2.2.1⟩

/-- The Lie lattice over the maximal unramified integers, obtained from a smooth
model of the depth subgroup as in KP §13.3.1. -/
def moyPrasadDepthLie (t : ℝ≥0) : Submodule O (GenericLie O H) :=
  (B.moyPrasadDepthModel hT x t).model.lieLattice

/-- The type of a Moy–Prasad homomorphism over the maximal unramified field. -/
abbrev UnramifiedMoyPrasadHom (r s : ℝ≥0) :=
  MoyPrasadHom (B.minimalCongruentMoyPrasad hT x r)
    (B.moyPrasadDepthLie hT x r).toAddSubgroup (B.moyPrasadDepthLie hT x s).toAddSubgroup

/-- The two smooth models at depths `r₀` and `s - n` and the identifications used to
apply Proposition A.5.19 at levels `n` and `2n`. -/
structure MoyPrasadCongruenceData (r s : ℝ≥0) where
  r₀ : ℝ≥0
  n : ℕ+
  r₀_lt_one : r₀ < 1
  depth_eq : r = r₀ + (n : ℕ)
  depth_le : r ≤ s
  upper_bound : s ≤ r₀ + 2 * (n : ℕ)
  source : B.MoyPrasadDepthModel hT x r₀
  denominator : B.MoyPrasadDepthModel hT x (s - (n : ℕ))
  points_eq : B.minimalCongruentMoyPrasad hT x r = source.model.congruenceSubgroupAt n
  source_lie_eq : B.moyPrasadDepthLie hT x r = source.model.lieLatticeAt n
  denominator_lie_eq : B.moyPrasadDepthLie hT x s = denominator.model.lieLatticeAt n
  lattice_bound : source.model.lieLatticeAt (n + n) ≤ denominator.model.lieLatticeAt n

variable {B hT x}

/-- The congruence homomorphism for admissible models, obtained by truncating the
Proposition A.5.19 map of the depth-`r₀` model. -/
def MoyPrasadCongruenceData.hom {r s : ℝ≥0} (D : B.MoyPrasadCongruenceData hT x r s) :
    B.UnramifiedMoyPrasadHom hT x r s :=
  MoyPrasadHom.ofTruncatedCongruenceLieHom D.source.smooth
    (by change (D.n : ℕ) ≤ ((D.n + D.n : ℕ+) : ℕ)
        rw [PNat.add_coe]
        exact Nat.le_add_right _ _)
    (by rw [PNat.add_coe, two_mul]) D.lattice_bound
    D.points_eq D.source_lie_eq D.denominator_lie_eq

variable (B hT x)

/-- The homomorphism is the congruence comparison for smooth models of the two starting
depths in alternative (2). -/
def IsMoyPrasadCongruenceHom {r s : ℝ≥0} (φ : B.UnramifiedMoyPrasadHom hT x r s) : Prop :=
  ∃ D : B.MoyPrasadCongruenceData hT x r s, D.hom = φ

end MaximalUnramified.BuildingData

end Langlands.Geometry.Building
