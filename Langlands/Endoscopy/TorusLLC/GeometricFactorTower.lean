import Langlands.Endoscopy.TorusLLC.GeometricFactor
import Langlands.GroupTheory.SectionTransferTower

/-! # Independence of the section and comparison in towers -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC.FiniteSplitting

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality
open TorusPointsTensorGalois NormalizedTwoCocycle GroupExtensionPushout
open scoped CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false

variable (F K : Type) [Field F] [Field K] [Algebra F K]
    [Algebra K (AlgebraicClosure F)] [IsScalarTower F K (AlgebraicClosure F)]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hs : IsSplitTorus (baseChanged F K T).toGrp)
    {W : Type} [Group W] [TopologicalSpace W] (projW : W →ₜ* Gal(AlgebraicClosure F/F))
    {q : W →* Gal(K/F)}
    (hq : ∀ (w : W) (x : K), projW w (algebraMap K (AlgebraicClosure F) x) =
      algebraMap K (AlgebraicClosure F) (q w x))
    [FiniteDimensional F K] (s : Section q) (r : q.ker →* Kˣ)

local notation "M" => cocharacterLattice (baseChanged F K T)
local notation "D" => latticeRepresentation F K T
local notation "ρ" => torusAction F (AlgebraicClosure F) T
local notation "Ω" => AlgebraicClosure F
local notation "Y" => cocharacterLattice (baseChanged F Ω T)
local notation "d" => cocharacterLattice.galoisRepresentation F K T

omit [TopologicalSpace W] [FiniteDimensional F K] [Algebra K Ω] [IsScalarTower F K Ω] in
lemma unitPoint_add (ν ξ : M) (a : Kˣ) :
    unitPoint F K T (ν + ξ) a = unitPoint F K T ν a * unitPoint F K T ξ a := by
  simp only [unitPoint, MonoidHom.coe_mk, OneHom.coe_mk, TensorProduct.tmul_add, map_add, toMul_add]

/-- The coordinate character comparing two choices of quotient representatives. -/
def sectionChange (t : Section q) (φ : Points F K T →* ℂˣ) : M →+ Additive ℂˣ where
  toFun ν := Additive.ofMul (∏ g : Gal(K/F),
    φ (unitPoint F K T ((d) g ν) (r (s.kernelPart (t g)))))
  map_zero' := by
    simp [unitPoint]
  map_add' ν ξ := by
    simp only [map_add, unitPoint_add, map_mul, Finset.prod_mul_distrib, ofMul_mul]

include hq in
lemma factorDual_change (t : Section q) (φ : Points F K T →* ℂˣ) (w : W) :
    let b := writeDual F K T hs (sectionChange F K T s r t φ)
    factorDual F K T hs t r φ w = b * factorDual F K T hs s r φ w * (projW w • b⁻¹) := by
  dsimp only
  apply coord_ext F K T hs
  intro ν
  rw [coord_mul, coord_mul, coord_smul F K T hs projW q hq, coord_inv, coord_writeDual,
    coord_writeDual, coord_factorDual, coord_factorDual]
  let f : Gal(K/F) → q.ker →* ℂˣ := fun g =>
    φ.comp ((unitPoint F K T ((d) g ν)).comp r)
  have he := s.prod_factor_change t f w
  simp only [f, MonoidHom.comp_apply, map_mul d, Module.End.mul_apply] at he
  exact he

open GroupExtensionPushout.Section

section Tower

variable (L : Type) [Field L] [Algebra F L] [Algebra L (AlgebraicClosure F)]
    [IsScalarTower F L (AlgebraicClosure F)] [FiniteDimensional F L]
    (hl : IsSplitTorus (baseChanged F L T).toGrp)
    (Q : W →* Gal(L/F)) (p : Gal(L/F) →* Gal(K/F))
    (hQ : ∀ (w : W) (x : L), projW w (algebraMap L (AlgebraicClosure F) x) =
      algebraMap L (AlgebraicClosure F) (Q w x))
    (hp : ∀ (w : W) (x : K), projW w (algebraMap K (AlgebraicClosure F) x) =
      algebraMap K (AlgebraicClosure F) (p (Q w) x))
    (a : Section (p.comp Q)) (b : Section (innerQuotient Q p))
    (u : (p.comp Q).ker →* Kˣ) (v : Q.ker →* Lˣ)
    (htr : ∀ n : (p.comp Q).ker,
      MonoidHom.transfer ((geometricUnits F L v).comp (innerKernel Q p)) n =
        geometricUnits F K u n)

include hQ hp htr in
theorem geometricFactor_composite (φ : Points F Ω T →* ℂˣ) (w : W) :
    geometricFactor F L T hl (composite Q p a b) v φ w = geometricFactor F K T hs a u φ w := by
  classical
  apply (AnalyticDual.character ρ).injective
  apply MonoidHom.ext
  intro m
  let ν := m.toAdd
  change AnalyticDual.coordinates ρ (geometricFactor F L T hl (composite Q p a b) v φ w) ν =
    AnalyticDual.coordinates ρ (geometricFactor F K T hs a u φ w) ν
  rw [geometricFactor_apply F L T hl projW hQ,
    geometricFactor_apply F K T hs projW (q := p.comp Q) hp]
  let f : Gal(K/F) → (AlgebraicClosure F)ˣ →* ℂˣ := fun g =>
    φ.comp (unitPoint F Ω T ((ρ) (projW (a g)) ν))
  refine Eq.trans ?_ ((prod_composite_factor Q p a b
    (fun g => (f g).comp (geometricUnits F L v)) w).trans ?_)
  · refine Finset.prod_congr rfl fun h _ => ?_
    have e : (p.comp Q) (composite Q p a b h) = (p.comp Q) (a (p h)) := by
      rw [a.map_apply, MonoidHom.comp_apply, map_apply]
    rw [action_eq_of_quotient_eq F K T hs projW (q := p.comp Q) hp e ν]
    rfl
  · refine Finset.prod_congr rfl fun g _ => ?_
    change _ = f g (geometricUnits F K u (a.factor g w))
    rw [← htr, transfer_factor b, transfer_factor b, map_prod]
    rfl

variable [IsAffine T.X.left]

include hQ hp htr b in
theorem Matches.tower (t : Section Q) {z : ordinaryCocycles ρ projW}
    {χ ψ : TorusPoints F T →* ℂˣ} (hz : Matches F K T hs projW a u z χ)
    (hz' : Matches F L T hl projW t v z ψ) : χ = ψ := by
  obtain ⟨φ, hφ⟩ := exists_point_extension F Ω T χ
  obtain ⟨c, hc⟩ := (Matches.geometric_iff F K T hs projW a u hz φ).mp hφ
  let φ' := φ.comp (GaloisPoint.relativeExtend F L Ω T.toGrp)
  let e := writeDual F L T hl (sectionChange F L T (composite Q p a b) v t φ')
  have he := (Matches.geometric_iff F L T hl projW t v hz' φ).mpr (by
    refine ⟨e * c, fun w => ?_⟩
    have h : geometricFactor F L T hl t v φ w = e *
        geometricFactor F L T hl (composite Q p a b) v φ w * (projW w • e⁻¹) :=
      factorDual_change F L T hl projW hQ (composite Q p a b) v t φ' w
    rw [h, geometricFactor_composite F K T hs projW L hl Q p hQ hp a b u v htr, hc,
      mul_inv, smul_mul']
    ac_rfl)
  exact MonoidHom.ext fun x => (hφ x).trans (he x).symm

end Tower

end Langlands.Endoscopy.TorusLLC.FiniteSplitting
