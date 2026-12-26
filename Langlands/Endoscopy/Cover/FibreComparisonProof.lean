import Langlands.Endoscopy.Cover.FibreComparison

/-! # The aligned conjugator and comparison on a torus fibre -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor Langlands.GroupTheory
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u

private theorem primeLaw {S V : Type u} [Group S] [Group V]
    (E : GroupExtension (rootsOfUnity 2 ℂ) V S) (t : S) (P : V → ℂ)
    (θ : V →* ℂˣ) (η₃ : S →* ℂˣ) (Δ : ℂ)
    (hP : P ∈ genuineSpace E (rootsOfUnity 2 ℂ).subtype)
    (hΔ : ∀ x, E.rightHom x = t → Δ = (P x)⁻¹ * (θ x : ℂ) * (η₃ t : ℂ)) :
    PrimeFibreLaw E t P θ η₃ Δ := by
  intro A B Z Y _ _ _ _ R e C X I ν lam μ₁ hi hp ht dx
  have hν (z) : ν (X.inl z) = (lam z)⁻¹ := by
    have hz := ht.2.1.auxiliary z
    change θ (e 1) * (η₃ (X.rightHom (X.inl z)) * ν (X.inl z)) = (lam z)⁻¹ at hz
    simpa using hz
  have hg : P ∘ e ∈ genuineSpace R (rootsOfUnity 2 ℂ).subtype := by
    intro z r
    change P (e (R.inl z * r)) = _
    rw [map_mul, hi]
    exact hP z (e r)
  obtain ⟨hC, hX, hcomp⟩ := ht.2.2 _ hg 1
  refine ⟨ht.1, hC, hν, ?_, ?_⟩
  · intro y _ z
    rw [map_mul, hν, Units.val_mul, mul_left_comm]
  intro p hpt
  obtain ⟨r, hr⟩ := R.rightHom_surjective (X.rightHom p.val.2)
  let b : Pullback R.rightHom X.rightHom := ⟨(r, p.val.2), hr⟩
  refine Eq.trans ?_ (hcomp p)
  have hx := hX.2.1 b
  change primeOnTorus R X _ _ 1 p.val.2 = 1 * (P (e r))⁻¹ *
    ((θ (e r) * (η₃ (X.rightHom p.val.2) * ν p.val.2) : ℂˣ) : ℂ) at hx
  rw [hx, hpt, hΔ _ ((hp r).trans (hr.trans hpt)), one_mul, Units.val_mul, Units.val_mul,
    mul_assoc, mul_assoc]

private theorem alignedThird (dual : TorusDualityStatement.{u})
    (uniq : DeltaIIIOneValueEqStatement.{u})
    {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)
    (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F)) (sT : Multiplicative (a.lattice K) →* ℂˣ)
    (ht : affinePointsTarget a.torus.toGrp a.inclusion (CommAlgCat.of F F) γT = γG)
    (hc : CentralizerLeTorus F K a γT)
    (hv : ∃ v, IsDeltaIIIOneValue F K a γG γT sT v) : deltaIIIOne F K a γG γT sT = 1 := by
  obtain ⟨_, _, κ, _, hκ, _⟩ := hv
  obtain ⟨e, he, _⟩ := (dual F K a.scTorus a.scPreimage_isTorus).1.2.2.2
  apply uniq F K G a γG γT sT 1 hc
  refine ⟨1, κ, ?_, hκ, (he κ 1 _).mp (by rw [map_one, inv_one])⟩
  refine ⟨⟨1, fun σ τ => by simp⟩, IsLocallyConstant.one, ⟨1, ?_, ?_⟩, rfl⟩
  · rw [map_one, one_mul, inv_one, mul_one, ← ht]
    exact DFunLike.congr_fun (affinePointsTarget_naturality a.torus.toGrp a.inclusion
      (CommAlgCat.ofHom (Algebra.ofId F K))) γT
  · intro σ
    change scTorusPoints F K a 1 = _
    simp

set_option maxHeartbeats 1200000 in
theorem fibreComparison : FibreComparisonStatement := by
  intro dual uniq cent pin roots diff vert rootPin maxT change F K _ _ _ _ _ _ _ W _ _ L aL D D'
    q G H _ _ _ _ a₀ _ _ d dG dH ℓ pair art jH s₀ sH inv data γH γG c reg hc iso ht ρ τ S A hr
  have hcT := cent F K W L aL D' q G H a₀ d dG dH ℓ pair art jH s₀ sH data γH γG c reg hc
  have h1 : choiceDeltaIIIOne a₀ γG c = 1 :=
    congrArg Units.val (alignedThird dual uniq A γG c.image c.sT ht hcT hc.deltaIIIOne)
  have val := isDeltaIIITwoValue_deltaIIITwo D' c.rootDatum c.base c.rootDatumH c.baseH
    ρ τ q (pair c.torus) (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH
    hc.deltaIIITwo
  obtain ⟨a, ha, h3⟩ := val.2.2.2.2
  refine ⟨hc.sT.trans inv.2, h1, a, ha, ?_⟩
  intro η₃
  have hη : choiceDeltaIIITwo D' q pair s₀ sH c = (η₃ c.image : ℂ) := congrArg Units.val h3
  obtain ⟨hT, hS, E, hi, hp, ⟨θ, hθ, _⟩, ⟨P, hP, _⟩, hall⟩ := pin roots diff vert rootPin maxT
    change F K W L aL D D' q G H a₀ d dG dH ℓ pair art jH s₀ sH inv data γH γG c reg hc iso hr
  obtain ⟨hg, _, hev⟩ := hall P hP
  refine ⟨hη, hT, hS, E, hi, hp, θ, P, hθ, hP, primeLaw E _ P θ η₃ _ hg ?_⟩
  intro x hx
  unfold pinnedWithoutIV
  rw [h1, mul_one, hη, (hev θ hθ x hx).2]

end Langlands.Endoscopy.Cover
