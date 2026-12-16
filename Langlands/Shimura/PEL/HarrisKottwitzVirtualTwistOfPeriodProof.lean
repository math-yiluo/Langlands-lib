import Langlands.Shimura.PEL.HarrisKottwitzVirtualTwistOfPeriodStatement
import Langlands.AbelianScheme.ConnectedIsogenyRationalIso
import Langlands.AbelianScheme.PDivisibleGroupPrimeLocalReflectionProof
import Langlands.AbelianScheme.Tate.PrimeToPIntegralLatticeReflection
import Langlands.Geometry.FormalGroup.DieudonneIntegralReflectionProof

/-! # The prime-local twist determined by the crystalline period image: proof -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry Langlands.AbelianScheme
open scoped TensorProduct

universe u

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne

/-- Prime-local homomorphisms of abelian schemes inject into rational ones over
any base, since actual Hom groups are torsion free. -/
private theorem homPToHom0_injective_any (p : ℕ) [Fact p.Prime] {S : Scheme.{u}}
    (A B : AbelianScheme S) : Function.Injective (homPToHom0 p A B) := by
  let _ : Module.IsTorsionFree ℤ (A ⟶ B) := .of_smul_eq_zero (by
    intro n f hf
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      apply Tate.hom_nsmul_injective_of_pos (Int.natAbs_pos.mpr hn)
      change n.natAbs • f = n.natAbs • (0 : A ⟶ B)
      rw [nsmul_zero]
      exact natAbs_nsmul_eq_zero.mpr hf)
  exact Module.Flat.rTensor_preserves_injective_linearMap
    (PrimeLocalIntegers.toRat p).toAddMonoidHom.toIntLinearMap
    (PrimeLocalIntegers.toRat_injective (p := p))

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  (d : FiniteSource p k)

local notation "W" => WittVector p k
local notation "QW" => FractionRing (WittVector p k)
local notation "SpecK" => Spec (CommRingCat.of k)

private theorem pull_comp {X Y Z : AbelianScheme SpecK}
    (f : Rationalization.of X ⟶ Rationalization.of Y)
    (g : Rationalization.of Y ⟶ Rationalization.of Z) :
    d.data.pull p k X Z (f ≫ g) = (d.data.pull p k X Y f).comp (d.data.pull p k Y Z g) := by
  unfold VirtualDieudonne.pull virtualTowerMap
  rw [Functor.map_comp]
  exact d.data.realization.rationalMap_comp _ _

private theorem pull_id (X : AbelianScheme SpecK) :
    d.data.pull p k X X (𝟙 (Rationalization.of X)) = LinearMap.id := by
  unfold VirtualDieudonne.pull virtualTowerMap
  have h := (rationalPDivisibleGroupFunctor (CommRingCat.of k) p).map_id (Rationalization.of X)
  exact (congrArg (d.data.realization.rationalMap (G := X.pDivisibleGroup p)
    (H := X.pDivisibleGroup p)) h).trans (d.data.realization.rationalMap_id _)

private theorem pull_inv_hom {X Y : AbelianScheme SpecK}
    (e : Rationalization.of X ≅ Rationalization.of Y)
    (v : (d.data.realization.obj (Y.pDivisibleGroup p)).RationalSpace) :
    d.data.pull p k Y X e.inv (d.data.pull p k X Y e.hom v) = v := by
  rw [← LinearMap.comp_apply, ← pull_comp, e.inv_hom_id, pull_id, LinearMap.id_apply]

private theorem pull_homToHom0 {X Y : AbelianScheme SpecK} (f : X ⟶ Y)
    (y : (d.data.realization.obj (Y.pDivisibleGroup p)).X) :
    d.data.pull p k X Y (homToHom0 f) ((1 : QW) ⊗ₜ[W] y) =
      ((1 : QW) ⊗ₜ[W] (abelianPull d.D f y : (d.data.realization.obj (X.pDivisibleGroup p)).X) :
        (d.data.realization.obj (X.pDivisibleGroup p)).RationalSpace) := by
  unfold VirtualDieudonne.pull virtualTowerMap
  erw [rationalPDivisibleGroupFunctor_map_homToHom0, d.data.realization.rationalMap_ofHom]
  rfl

private theorem rationalFrobenius_iterate_tmul (M : DieudonneModule p k) (m : ℕ) (x : M.X) :
    M.rationalFrobenius^[m] ((1 : QW) ⊗ₜ[W] x) = (1 : QW) ⊗ₜ[W] (M.F^[m] x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      DieudonneModule.rationalFrobenius_tmul, map_one]

private theorem exists_twist
    (hD : DieudonneRealization.IntegralReflectionStatement.{0})
    (hA : PDivisibleGroupPrimeLocalReflectionStatement.{0})
    (B : AbelianScheme SpecK) {r : ℕ} (hr : 0 < r) {φ : SpecK ⟶ SpecK}
    (hc : (p : Γ(SpecK, ⊤)) = 0) (hφ : φ = (SpecK).iterateFrobenius Fact.out hc r)
    (π : Rationalization.of B ≅ Rationalization.of B)
    (hI : (d.data.realization.obj (B.pDivisibleGroup p)).rationalFrobenius^[r] ''
        Set.range (fun z : (d.data.realization.obj (B.pDivisibleGroup p)).X => (1 : QW) ⊗ₜ[W] z) =
      d.data.pull p k B B π.hom ''
        Set.range (fun z : (d.data.realization.obj (B.pDivisibleGroup p)).X => (1 : QW) ⊗ₜ[W] z)) :
    ∃ w : (CoefficientExtension.of ((baseChange φ).obj B) : PrimeToPCategory p SpecK) ≅
        CoefficientExtension.of B,
      (endPToEnd0 p B (virtualFrobeniusP φ hc r hφ w)).asHom = π.hom := by
  let M := d.data.realization.obj (B.pDivisibleGroup p)
  let I : Set M.RationalSpace := Set.range (fun z : M.X => (1 : QW) ⊗ₜ[W] z)
  let B' := (baseChange φ).obj B
  let F := relativeFrobenius Fact.out hc r hφ B
  let i : Rationalization.of B ≅ Rationalization.of B' :=
    (isIsogeny_relativeFrobenius Fact.out r hφ B).rationalIso F
  let D := d.data.realization
  let N := D.obj (B'.pDivisibleGroup p)
  have hi : i.hom = homToHom0 F := rfl
  have hrange : Set.range (M.F^[r]) = Set.range (abelianPull d.D F) :=
    abelianPull_period d.D d.frobenius hc r hr hφ B
  -- The pullback of `i.hom` on the integral module is the integral pullback of `F`.
  have hpullF (y : N.X) : d.data.pull p k B B' i.hom ((1 : QW) ⊗ₜ[W] y) =
      ((1 : QW) ⊗ₜ[W] (abelianPull d.D F y : M.X) : M.RationalSpace) := by
    rw [hi]
    exact pull_homToHom0 d F y
  -- Integrality of `i.inv ≫ π.hom`.
  have hu (x : M.X) : ∃ y : N.X,
      D.rationalMap (virtualTowerMap p k (X := B') (Y := B) (i.inv ≫ π.hom))
        ((1 : QW) ⊗ₜ[W] x) = (1 : QW) ⊗ₜ[W] y := by
    have hx : d.data.pull p k B B π.hom ((1 : QW) ⊗ₜ[W] x) ∈ M.rationalFrobenius^[r] '' I := by
      rw [hI]
      exact ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hx
    obtain ⟨y, hy⟩ : M.F^[r] z ∈ Set.range (abelianPull d.D F) := hrange ▸ ⟨z, rfl⟩
    refine ⟨y, ?_⟩
    change d.data.pull p k B' B (i.inv ≫ π.hom) ((1 : QW) ⊗ₜ[W] x) = _
    rw [pull_comp, LinearMap.comp_apply, ← hz]
    change d.data.pull p k B' B i.inv (M.rationalFrobenius^[r] ((1 : QW) ⊗ₜ[W] z)) = _
    rw [rationalFrobenius_iterate_tmul, ← hy, ← hpullF, pull_inv_hom]
  -- Integrality of `π.inv ≫ i.hom`.
  have hu' (y : N.X) : ∃ x : M.X,
      D.rationalMap (virtualTowerMap p k (X := B) (Y := B') (π.inv ≫ i.hom))
        ((1 : QW) ⊗ₜ[W] y) = (1 : QW) ⊗ₜ[W] x := by
    obtain ⟨z, hz⟩ : abelianPull d.D F y ∈ Set.range (M.F^[r]) := hrange ▸ ⟨y, rfl⟩
    have hx : M.rationalFrobenius^[r] ((1 : QW) ⊗ₜ[W] z) ∈
        d.data.pull p k B B π.hom '' I := by
      rw [← hI]
      exact ⟨_, ⟨z, rfl⟩, rfl⟩
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hx
    refine ⟨x, ?_⟩
    change d.data.pull p k B B' (π.inv ≫ i.hom) ((1 : QW) ⊗ₜ[W] y) = _
    rw [pull_comp, LinearMap.comp_apply, hpullF, ← hz, ← rationalFrobenius_iterate_tmul, ← hx,
      pull_inv_hom]
  obtain ⟨h, hh⟩ := hD D (virtualTowerMap p k (X := B') (Y := B) (i.inv ≫ π.hom)) hu
  obtain ⟨h', hh'⟩ := hD D (virtualTowerMap p k (X := B) (Y := B') (π.inv ≫ i.hom)) hu'
  obtain ⟨g, hg⟩ := hA p k B' B (i.inv ≫ π.hom) h hh
  obtain ⟨g', hg'⟩ := hA p k B B' (π.inv ≫ i.hom) h' hh'
  let w : (CoefficientExtension.of B' : PrimeToPCategory p SpecK) ≅ CoefficientExtension.of B :=
    { hom := g
      inv := g'
      hom_inv_id := by
        apply homPToHom0_injective_any p B' B'
        change homPToHom0 p B' B' (compP p B' B B' g g') = homPToHom0 p B' B' (idP p B')
        rw [homPToHom0_compP, homPToHom0_idP, hg, hg']
        change (i.inv ≫ π.hom) ≫ (π.inv ≫ i.hom) = 𝟙 _
        simp
      inv_hom_id := by
        apply homPToHom0_injective_any p B B
        change homPToHom0 p B B (compP p B B' B g' g) = homPToHom0 p B B (idP p B)
        rw [homPToHom0_compP, homPToHom0_idP, hg, hg']
        change (π.inv ≫ i.hom) ≫ (i.inv ≫ π.hom) = 𝟙 _
        simp }
  refine ⟨w, ?_⟩
  change homPToHom0 p B B (compP p B B' B (homToHomP p F) g) = π.hom
  rw [homPToHom0_compP, homPToHom0_homToHomP, hg]
  change i.hom ≫ (i.inv ≫ π.hom) = π.hom
  simp

/-- The reduction of the period twist statement to the two integrality
reflections, through the Dieudonné module and through the `p`-divisible group. -/
theorem virtualTwistOfPeriodImage_of_reflections
    (hD : DieudonneRealization.IntegralReflectionStatement.{0})
    (hA : PDivisibleGroupPrimeLocalReflectionStatement.{0}) :
    VirtualTwistOfPeriodImageStatement := by
  intro p _ k _ _ _ d B r hr φ hc hφ π M I hI
  exact exists_twist d hD hA B hr hc hφ π hI

/-- Conditional form of `VirtualTwistOfPeriodImageStatement`, from the two
reflection statements for integrality. -/
theorem virtualTwistOfPeriodImage_of
    (hD : DieudonneRealization.IntegralReflectionStatement.{0})
    (hA : PDivisibleGroupPrimeLocalReflectionStatement.{0}) :
    VirtualTwistOfPeriodImageStatement :=
  virtualTwistOfPeriodImage_of_reflections hD hA

/-- Converse to `FiniteSource.period`: equality of the images of the Witt
lattice under `F^r` and under the pullback by `π` exhibits `π` as the virtual
Frobenius of a prime-local identification `B^{(p^r)} ≅ B`. -/
theorem virtualTwistOfPeriodImage : VirtualTwistOfPeriodImageStatement :=
  virtualTwistOfPeriodImage_of_reflections
    DieudonneRealization.exists_ofHom_of_rationalMap_integral.{0}
    pDivisibleGroupPrimeLocalReflection.{0}

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne
