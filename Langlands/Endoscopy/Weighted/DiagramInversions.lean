import Langlands.Endoscopy.Weighted.DiagramChange
import Langlands.Endoscopy.Weighted.FoldedWord

/-! # The type R3 inversion set in root field coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard Principal RootCharacter RootOrbitUnits

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramRootChart

/-- A Galois orbit representative and an embedding of its root field. -/
abbrev Place (R : DiagramRootChart C K S) (Ω : Type) [Field Ω] [Algebra F Ω] :=
  Σ i : R.Index, R.rootField i →ₐ[F] Ω

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] {Ω : Type} [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
  [Algebra K Ω] [IsScalarTower F K Ω]
  {W U V U' V' : Type*} [Group W] [TopologicalSpace W] [CommGroup U] [CommGroup V]
  [CommGroup U'] [CommGroup V'] {X : TorusComplex Gal(Ω/F) U V} {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  {s : D.Y →+ Additive ℂˣ}

namespace CorootSystem
variable (b : R.CorootSystem hp reg Q s z) (x : R.Ratios)

/-- On an asymmetric pair each embedding stands for the positive member
of a pair of opposite roots. On a symmetric orbit we use only the
embeddings in the positive gauge. -/
def coroot (k : R.Place Ω) : Ωˣ →* U :=
  if h : R.Symmetric k.1 then (b.symmetric k.1 h).r.eval k.2
  else if k.2 ∈ b.positive k.1 h then (b.asymmetric k.1 h).eval k.2
  else ((b.asymmetric k.1 h).eval k.2)⁻¹

def Inverts (σ : Gal(Ω/F)) (k : R.Place Ω) : Prop :=
  if h : R.Symmetric k.1 then k.2 ∈ (b.symmetric k.1 h).g.pos ∧
    σ.symm.toAlgHom.comp k.2 ∉ (b.symmetric k.1 h).g.pos
  else if k.2 ∈ b.positive k.1 h then σ.symm.toAlgHom.comp k.2 ∉ b.positive k.1 h
  else σ.symm.toAlgHom.comp k.2 ∈ b.positive k.1 h

def inversions (σ : Gal(Ω/F)) : Finset (R.Place Ω) := Finset.univ.filter (b.Inverts σ)

/-- Evaluate the coroot at each inversion on the specified geometric data. -/
def product (v : R.Place Ω → Ωˣ) (σ : Gal(Ω/F)) : U :=
  ∏ k ∈ b.inversions σ, b.coroot k (v k)

theorem product_mul (u v : R.Place Ω → Ωˣ) (σ : Gal(Ω/F)) :
    b.product (u * v) σ = b.product u σ * b.product v σ := by
  simp only [product, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

theorem change_apply (σ : Gal(Ω/F)) : (b.change x).val σ =
    b.product (fun k => Units.map k.2.toMonoidHom (x.val k.1)) σ := by
  change ((splittingChanges X).subtype (∏ i, b.row x i)) σ = _
  rw [map_prod, Finset.prod_apply, product, inversions, Finset.prod_filter, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : R.Symmetric i
  · rw [row, dite_eq_left h]
    change (b.symmetric i h).r.inversionProduct (b.symmetric i h).g (x.scalar i h) σ = _
    unfold RootOrbitUnits.Coroot.inversionProduct
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Inverts, coroot, dite_eq_left h, Ratios.scalar]
  · rw [row, dite_eq_right h]
    change (b.asymmetric i h).inversionProduct (b.positive i h) (x.val i) σ = _
    rw [AsymmetricCoroot.inversionProduct]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ b.positive i h <;> by_cases hk : σ.symm.toAlgHom.comp j ∈ b.positive i h <;>
      simp [Inverts, coroot, h, hj, hk]

/-- One label for each inversion from a multipliable orbit, recording
its doubled root. -/
def doubleInversions (σ : Gal(Ω/F)) : Finset (R.Place Ω) :=
  (b.inversions σ).filter fun k => (R.orbit k.1).Multipliable

variable [CharZero K] [CharZero Ω]

theorem typeThree_apply (σ : Gal(Ω/F)) :
    (b.change R.typeThreeRatios).val σ = ∏ k ∈ b.doubleInversions σ, b.coroot k (Units.mk0 2 two_ne_zero) := by
  rw [change_apply, product, doubleInversions, Finset.prod_filter]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hm : (R.orbit k.1).Multipliable
  · simp only [typeThreeRatios, ite_eq_left hm]
    congr 1
    exact Units.ext (map_ofNat k.2 2)
  · simp [typeThreeRatios, hm]

open FoldedLift
variable {J : Type*} [Group J] (sc : U →* J)

/-- Expanded word for a Galois element with its transported coroots. -/
structure Expression (σ : Gal(Ω/F)) where
  word : List (Letter Ω J (R.Place Ω))
  transports : Transports sc (fun k => b.coroot k (Units.mk0 2 two_ne_zero)) 1 word
  nodup : (labels word).Nodup
  enumerates : (labels word).toFinset = b.doubleInversions σ

theorem Expression.compare {σ : Gal(Ω/F)} (e : b.Expression sc σ) :
    folded e.word = (sc ((b.change R.typeThreeRatios).val σ))⁻¹ * ambient e.word := by
  rw [b.typeThree_apply]
  exact compare_word _ _ _ _ e.transports e.nodup e.enumerates

end CorootSystem
end DiagramRootChart
end Langlands.Endoscopy.Weighted
