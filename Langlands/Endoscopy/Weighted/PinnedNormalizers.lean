import Langlands.Endoscopy.Weighted.DiagramRelative
import Langlands.Endoscopy.Weighted.DiagramPinnedArgument

/-! # The geometric cochain in rational pinning coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open Principal TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory

section
variable {Γ W U V U' V' J J' Y' L M : Type*} [Group Γ] [Group W]
  [CommGroup U] [CommGroup V] [CommGroup U'] [CommGroup V']
  [Group J] [Group J'] [MulDistribMulAction Γ J] [MulAction Γ Y']
  [Group L] [Group M] [MulDistribMulAction W L] [MulDistribMulAction W M]
  {C₀ : TorusComplex Γ U V} {D₀ : TorusComplex W U' V'}
  {B₀ : TwistedSpace J' Y'} {π : J →* J'} {ρ : L →* M}
  (Q : TorusComplex.Pairing C₀ D₀) (t : PinnedTorus C₀ B₀ π) (Z : WeilTorus D₀ ρ)

namespace PinnedTorus

/-- The torus in the coordinates of the rational pinning. -/
def based : U →* J := (MulAut.conj t.g).toMonoidHom.comp t.sc

def basedWord (σ : Γ) : J := MulAut.conj t.g (t.n σ)

theorem based_injective : Function.Injective t.based := (MulAut.conj t.g).injective.comp t.sc_injective

theorem based_action (σ : Γ) (v : U) :
    t.based (C₀.act₀ σ v) = t.basedWord σ * σ • t.based v * (t.basedWord σ)⁻¹ := by
  have e : t.sc (t.v σ) * t.sc (C₀.act₀ σ v) * (t.sc (t.v σ))⁻¹ = t.sc (C₀.act₀ σ v) := by
    rw [← map_mul, mul_comm, map_mul]; group
  have f : (t.sc (t.r σ))⁻¹ * t.sc (C₀.act₀ σ v) * t.sc (t.r σ) = t.sc (C₀.act₀ σ v) := by
    rw [← map_inv, ← map_mul, mul_comm, map_mul, map_inv]; group
  nth_rw 1 [← e] at f
  rw [t.coord,t.sc_equivariant] at f
  simp only [based,basedWord,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,
    smul_mul',smul_inv',t.sc_equivariant]
  have h := congrArg (fun a => t.g * a * t.g⁻¹) f.symm
  group at h ⊢
  exact h

end PinnedTorus

/-- Quotient of normalizer representatives, with `g` identifying their
pinning coordinates. -/
def normalizerRatio (σ : Γ) (n m g : J) : J := n * σ • g * m⁻¹ * g⁻¹

theorem normalizerRatio_boundary (σ : Γ) (n m g : J) (j : U →* J) (x v w : U)
    (hx : normalizerRatio σ n m g = j x) (hv : j w = n * σ • j v * n⁻¹) :
    normalizerRatio σ n m (j v * g) = j (x * (v⁻¹ * w)) := by
  rw [mul_comm x, mul_comm v⁻¹, mul_assoc, mul_comm (v⁻¹), ← mul_assoc]
  simp only [map_mul,map_inv,hv,← hx,normalizerRatio,smul_mul']
  group

variable {S₀ Y₀ A₀ : Type*} [TopologicalSpace Γ] [Group S₀]
  [MulDistribMulAction Γ S₀] [MulAction Γ Y₀] [MulAction S₀ Y₀] [SMulDistribClass Γ S₀ Y₀]
  {x₀ : MulAction.fixedPoints Γ Y₀} [CommGroup A₀] [MulDistribMulAction Γ A₀]
  (p : LieSplitting S₀ x₀ A₀) (χ : LocallyConstantH1 Γ A₀ →* ℂˣ)


namespace LieSplitting
variable {L₀ : ℂˣ} (i : OrbitEmbedding (p.orbit χ L₀) t)

def discrepancy : J := t.g * (i.incl p.g)⁻¹

def basedWord (σ : Γ) : J := MulAut.conj (i.incl p.g) (i.incl (p.n σ))

/-- Strip off all coroots, leaving the ratio of the two pinned words. -/
theorem normalizers (σ : Γ) :
    t.based ((t.relative i.j p.inverse).1 σ / t.r σ * i.j.incl (p.e (p.r σ))) =
      normalizerRatio σ (t.basedWord σ) (p.basedWord t χ i σ) (p.discrepancy t χ i) := by
  have hg : t.g = p.discrepancy t χ i * i.incl p.g := by simp [discrepancy]
  have he : t.sc (i.j.incl (p.e (p.r σ))) = i.incl (p.r σ).val := i.restrict (p.r σ)
  rw [div_eq_inv_mul]
  simp only [PinnedTorus.based,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply]
  rw [map_mul, map_mul, map_inv, he, p.relative_coord t χ i _ hg]
  simp only [normalizerRatio,difference,basedWord,PinnedTorus.basedWord,MulAut.conj_apply,
    map_mul,discrepancy]
  group

theorem based_ratio (σ : Γ) (u v : U) (h : t.r σ * u / i.j.incl (p.e (p.r σ)) = v) :
    t.based ((t.relative i.j p.inverse).1 σ * u) = t.based v *
      normalizerRatio σ (t.basedWord σ) (p.basedWord t χ i σ) (p.discrepancy t χ i) := by
  rw [← p.normalizers t χ i, ← map_mul, ← h]
  congr 1
  simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]

end LieSplitting
end

namespace DiagramTransferRoots
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

variable (q : DiagramTransferRoots R)

variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z)
variable [CharZero K] (ε : rationalPoints S.toGrp)
  {J J' Y' : Type*} [Group J] [Group J'] [MulDistribMulAction Gal(Ω/F) J]
  [MulAction Gal(Ω/F) Y'] {B₀ : TwistedSpace J' Y'} {π : J →* J'} (t : PinnedTorus X B₀ π)
  {S₀ Y₀ A₀ : Type*} [Group S₀] [MulDistribMulAction Gal(Ω/F) S₀]
  [MulAction Gal(Ω/F) Y₀] [MulAction S₀ Y₀] [SMulDistribClass Gal(Ω/F) S₀ Y₀]
  {x₀ : MulAction.fixedPoints Gal(Ω/F) Y₀} [CommGroup A₀] [MulDistribMulAction Gal(Ω/F) A₀]
  (l : LieSplitting S₀ x₀ A₀) (χ : LocallyConstantH1 Gal(Ω/F) A₀ →* ℂˣ) {L₀ : ℂˣ}
  (i : OrbitEmbedding (l.orbit χ L₀) t)

theorem geometric_ratio (hg : t.r = b.special q.a)
    (hl : ∀ σ, i.incl (l.r σ).val = t.sc (b.product (q.lieData b ε) σ)) (σ : Gal(Ω/F)) :
    t.based ((t.relative i.j l.inverse).1 σ * b.product (q.fullData b R.powers ε) σ) =
      t.based (b.product (q.combinedData b ε) σ) *
        normalizerRatio σ (t.basedWord σ) (l.basedWord t χ i σ) (l.discrepancy t χ i) := by
  apply l.based_ratio t χ i
  have he : i.j.incl (l.e (l.r σ)) = b.product (q.lieData b ε) σ :=
    t.sc_injective ((i.restrict (l.r σ)).trans (hl σ))
  rw [hg,he,q.combined_product]

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
