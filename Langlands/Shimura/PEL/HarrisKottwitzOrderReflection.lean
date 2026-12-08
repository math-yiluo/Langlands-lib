import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalDatum
import Langlands.AbelianScheme.Tate.PrimeIntegralLatticeReflection
import Langlands.AbelianScheme.Tate.PrimeLocalizedHom

/-! # Reflecting an order action from a prime Tate lattice -/

open CategoryTheory AlgebraicGeometry

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u v

namespace Langlands.AbelianScheme

variable {S : Scheme.{u}} {X Y : AbelianScheme S}

/-- Pull back a rational endomorphism across a rational isomorphism. -/
def rationalEndConj (e : Rationalization.of Y ≅ Rationalization.of X) :
    End0 X ≃ₐ[ℚ] End0 Y :=
  { e.symm.conj with
    map_add' := by
      intro r s
      apply CategoryTheory.End.ext
      change e.hom ≫ (r.asHom + s.asHom) ≫ e.inv =
        (e.hom ≫ r.asHom ≫ e.inv) + (e.hom ≫ s.asHom ≫ e.inv)
      simp only [Preadditive.add_comp, Preadditive.comp_add]
    commutes' := by
      intro q
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      apply CategoryTheory.End.ext
      change e.hom ≫ (q • 𝟙 _) ≫ e.inv = q • 𝟙 _
      simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id] }

theorem rationalEndConj_asHom (e : Rationalization.of Y ≅ Rationalization.of X) (r : End0 X) :
    (rationalEndConj e r).asHom = comp0 _ _ _ e.hom (comp0 _ _ _ r.asHom e.inv) :=
  rfl

namespace Tate.PrimeAdic

variable (p : ℕ) [Fact p.Prime] (T : Over S)

/-- The prime Tate map of the rational isomorphism intertwines the
conjugated endomorphism with the original endomorphism. -/
theorem rationalHomMap_rationalEndConj (e : Rationalization.of Y ≅ Rationalization.of X)
    (r : End0 X) (y : Rational Y T p) :
    rationalHomMap T p e.hom (rationalEndAction T p Y (rationalEndConj e r) y) =
      rationalEndAction T p X r (rationalHomMap T p e.hom y) := by
  have he : Rationalization.comp X Y X e.inv e.hom = Rationalization.identity X := e.inv_hom_id
  simp only [rationalEndAction_apply, rationalEndConj_asHom]
  change rationalHomMap T p e.hom (rationalHomMap T p
    (Rationalization.comp Y X Y e.hom (Rationalization.comp X X Y r.asHom e.inv)) y) = _
  simp only [rationalHomMap_comp, LinearMap.comp_apply]
  have hm := LinearMap.congr_fun (rationalHomMap_comp T p e.inv e.hom)
    (rationalHomMap T p r.asHom (rationalHomMap T p e.hom y))
  rw [he, rationalHomMap_identity, LinearMap.id_apply] at hm
  exact hm.symm

end Tate.PrimeAdic

end Langlands.AbelianScheme

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.PrimeLocalIntegers

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    (p : ℕ) [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    {S : Scheme.{u}} [IsLocallyNoetherian S] [ConnectedSpace S] (X : AbelianScheme S)
    (htor : TorsionFiniteEtaleStatement.{u})
    (hu : ∀ k : GroupScheme.Tate.Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (ρ : A →ₐ[ℚ] End0 X)

local notation "T" => Over.mk s

variable (hρ : ∀ b : Dat.order,
  ∀ x ∈ GroupScheme.Tate.PrimeAdic.integralImage X.toGrp (Over.mk s) p,
    Tate.PrimeAdic.rationalEndAction (Over.mk s) p X (ρ b) x ∈
      GroupScheme.Tate.PrimeAdic.integralImage X.toGrp (Over.mk s) p)

private def reflectOrderEnd (b : Dat.order) : EndP p X :=
  CategoryTheory.End.of (Tate.PrimeAdic.homPOfPrimeImage p htor
    (hu ⟨p, (Fact.out : p.Prime).pos, trivial⟩) s (ρ b).asHom
    (fun x => by
      obtain ⟨y, hy⟩ := hρ b (Tate.PrimeAdic.toRational X T p x) ⟨x, rfl⟩
      exact ⟨y, hy.symm⟩))

omit [IsCMField K] in
private theorem endPToEnd0_reflectOrderEnd (b : Dat.order) :
    endPToEnd0 p X (reflectOrderEnd D C p Dat X htor hu s ρ hρ b) = ρ b := by
  apply CategoryTheory.End.ext
  change homPToHom0 p X X (reflectOrderEnd D C p Dat X htor hu s ρ hρ b).asHom = (ρ b).asHom
  unfold reflectOrderEnd
  dsimp only
  rw [Tate.PrimeAdic.homPToHom0_homPOfPrimeImage]

/-- An order action preserving the prime integral Tate image lifts to an
action by localized endomorphisms. -/
def orderActionOfPrimeImage : Dat.order →ₐ[PrimeLocalIntegers p] EndP p X := by
  let f := reflectOrderEnd D C p Dat X htor hu s ρ hρ
  have hf (b : Dat.order) : endPToEnd0 p X (f b) = ρ b :=
    endPToEnd0_reflectOrderEnd D C p Dat X htor hu s ρ hρ b
  have hinj := endPToEnd0_injective p hu X
  refine
    { toFun := f
      map_one' := ?_
      map_mul' := ?_
      map_zero' := ?_
      map_add' := ?_
      commutes' := ?_ }
  · apply hinj
    rw [hf, map_one, Subalgebra.coe_one, map_one]
  · intro b c
    apply hinj
    rw [map_mul, hf, hf, hf, Subalgebra.coe_mul, map_mul]
  · apply hinj
    rw [hf, map_zero, Subalgebra.coe_zero, map_zero]
  · intro b c
    apply hinj
    rw [(endPToEnd0 p X).map_add, hf, hf, hf, Subalgebra.coe_add]
    exact ρ.map_add (b : A) (c : A)
  · intro r
    apply hinj
    rw [hf, endPToEnd0_algebraMap, Subalgebra.coe_algebraMap, algebraMap_eq_rat, AlgHom.commutes]

omit [IsCMField K] in
@[simp] theorem endPToEnd0_orderActionOfPrimeImage (b : Dat.order) :
    endPToEnd0 p X (orderActionOfPrimeImage D C p Dat X htor hu s ρ hρ b) = ρ b :=
  endPToEnd0_reflectOrderEnd D C p Dat X htor hu s ρ hρ b

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
