import Langlands.Stabilization.Global.OrbitalProducts

/-! # Evaluating the restricted orbital formulas on pure products -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global

namespace Langlands.Stabilization.Global

universe u i r

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {D : HeckeData F G} {τ : HeckeData.Symmetries F G} {S : Finset (Place F)}

namespace HeckeData

private theorem GroupsRows.product {R : Type r} {h : ∀ v, Sum.inl v ∈ S}
    {joint : D.infiniteTests τ →ₗ[ℂ] (R → ℂ)}
    {finite : ∀ p : FinitePlace F, D.localTests τ (.inr p) →ₗ[ℂ] (R → ℂ)}
    {row : ∀ v : S, D.localTests τ v.val →ₗ[ℂ] (R → ℂ)}
    (hr : GroupsRows h joint finite row)
    (hs : ∀ φ : ↥S → ℂ, ∏ v, φ v = (∏ v : InfinitePlace F, φ ⟨.inl v,h v⟩) *
      ∏ p : finitePlacesIn S, φ (selectedFinite S p))
    (f : ∀ v : S, D.localTests τ v.val) (x : D.infiniteTests τ)
    (hx : x.val = jointFactor h f) (j : R) :
    (∏ v : S, row v (f v) j) = joint x j *
      ∏ p ∈ finitePlacesIn S, finite p (finiteFactors f p) j := by
  rw [hs, hr.infinite f x hx, ← Finset.prod_attach (finitePlacesIn S), Finset.attach_eq_univ]
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro p _
  have he : finiteFactors f p.val = f (selectedFinite S p) := by
    unfold finiteFactors
    exact dite_eq_left p.property
  rw [he, hr.place p]
  rfl

end HeckeData

omit [NumberField F] in
private theorem unitsCongr {R : Type r} {T : Finset (FinitePlace F)}
    {a b : FinitePlace F → R → ℂ} (hu : ∀ p ∉ T, a p = b p) (j : R) {c : ℂ}
    (h : HasProd (fun p : {p // p ∉ T} => b p.val j) c) :
    HasProd (fun p : {p // p ∉ T} => a p.val j) c := by
  have he : (fun p : {p // p ∉ T} => a p.val j) = fun p => b p.val j := by
    funext p
    rw [hu p.val p.property]
  rwa [he]

theorem orbitalProducts : OrbitalProductsStatement.{u,i,r} := by
  intro hj hp ht
  constructor
  · intro F _ _ G _ W _ _ L a D τ S A U B htw hi hr
    obtain ⟨hs,hm⟩ := hj hp ht B.infinity
    constructor
    · intro g f hg
      apply hi g
      rw [hg]
      exact (hm B.source f).2 htw
    · intro e p h
      obtain ⟨_,_,_,_,_,hR,_,hu⟩ := hr e
      rw [hR.sourceUnit p h, hR.targetUnit p h, hu p h]
    · intro g f hg e j
      obtain ⟨M,N,R,hM,_,hR,hF,_⟩ := hr e
      obtain ⟨x,hx,he⟩ := (hm B.source f).1
      have hg' : g.val = D.restricted τ M.K (finitePlacesIn S) x (HeckeData.finiteFactors f) := by
        rw [hM, hg, he]
      obtain ⟨b,hb,hg''⟩ := hF.source g x _ hg' j
      refine ⟨b, unitsCongr hR.sourceUnit j hb, ?_⟩
      rw [hR.weight, hR.source.product hs f x hx j, ← mul_assoc, hg'']
    · intro e g f hg j
      obtain ⟨M,N,R,_,hN,hR,hF,_⟩ := hr e
      obtain ⟨x,hx,he⟩ := (hm (B.target e) f).1
      have hg' : g.val = (A.H e.val).restricted (A.σ e.val) N.K (finitePlacesIn S) x
          (HeckeData.finiteFactors f) := by
        rw [hN, hg, he]
      obtain ⟨b,hb,hg''⟩ := hF.target g x _ hg' j
      refine ⟨b, unitsCongr hR.targetUnit j hb, ?_⟩
      rw [hR.weight, hR.target.product hs f x hx j, ← mul_assoc, hg'']
  · intro F _ _ X E W _ _ L a H datum ell σ hH T U hT hU g hg e he
    exact hH.inactive T hT ⟨g.val,hg⟩ e (fun h => he (hU h))

end Langlands.Stabilization.Global
