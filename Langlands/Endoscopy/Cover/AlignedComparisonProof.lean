import Langlands.Endoscopy.Cover.AlignedComparison

/-! # From the classical pairings to the prime identities at an aligned choice -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor Langlands.GroupTheory
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u

private theorem compare_position (param : ParameterFibreStatement.{u})
    (square : CharacterSquareStatement.{u}) (rel : RelativeCharacterStatement.{u,u,u})
    (ev : WeilEvaluationStatement.{u,u,u})
    {Γ M W S V B : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    [Group W] [TopologicalSpace W] [CommGroup S] [TopologicalSpace S] [Group V]
    [Group B] [TopologicalSpace B] {ρ : Representation ℤ Γ M} {q : W →ₜ* Γ}
    {tr tx tG tH : TwoCocycle ρ} {r : ParameterCochain tr q} {u₀ : ParameterCochain tx q}
    {j : AnalyticDual ρ →* B} {g : weilPullback tG q →ₜ* B} {h : weilPullback tH q →ₜ* B}
    {E : GroupExtension (rootsOfUnity 2 ℂ) V S} {θ : V →* ℂˣ} {t : S} {pin : V → ℂ} {Δ : ℂ}
    {L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)} {hL : IsOrdinaryTorusLLC ρ q L}
    {hd : BoundedCochainLifting ρ q} (hcov : TorusCoverAt ρ q L hL hd)
    {c : W → Multiplicative M →* ℂˣ} {η₃ : S →* ℂˣ}
    (law : PrimeFibreLaw E t pin θ η₃ Δ) (realize : RealizesThirdCocycle r u₀ j g h c)
    (hθ : ∀ a, θ (E.inl a) = (a : ℂˣ))
    (ha : ∀ a : ordinaryCocycles ρ q, (∀ w, AnalyticDual.character ρ (a.val w) = c w) →
      (L a).toMonoidHom = η₃)
    (hs : ∀ z : ordinaryCocycles ρ q, (∀ w, z.val w = r.val w ^ 2) →
      ∀ v, θ v ^ 2 = L z (E.rightHom v)) :
    ComparesAtPosition r u₀ j g h E θ t pin Δ L hL hd := by
  intro N S₁ Z _ _ _ _ τ f P lam u' J tor hP d hJ hn hd₁ x y hx hy U U₁ R X X₁ i l v π l₁ pos
  obtain ⟨ratios, a, heq, boundary, unique⟩ := realize
  obtain ⟨k, hk⟩ := (ratios 1 1).exists
  obtain ⟨u₁, z, hu₁, hz, hmu, hmu₁, compare⟩ :=
    param rel ev f q P lam tr tx u' J tor L hP hL hJ hn hd hd₁ hcov x y hx hy u₀
  obtain ⟨hχ, _, values⟩ := compare r k a ⟨_, boundary 1 1 k hk⟩
  refine ⟨u₁, z, hu₁, hz, hχ, unique L hL hd hcov x y hx hy, hmu, hmu₁, ?_⟩
  intro χ hc
  obtain ⟨_, b, hb, detect⟩ := square rel ev ρ q L hL hd hcov x tr hx r
  refine ⟨((detect χ hc).2 E θ hθ).mp (hs b hb), ?_⟩
  intro e he I mu mu₁ hI hbase haux
  have law' : PrimeFibreLaw E t pin θ (L a).toMonoidHom Δ := by rw [ha a heq]; exact law
  exact values E e he.1 he.2.1 t pin θ Δ law' χ I mu mu₁ hc he.2.2 (hI 1 1 k hk) hbase haux

set_option synthInstance.maxHeartbeats 300000 in
theorem alignedComparison : AlignedComparisonStatement := by
  intro fibre matrices param square covers coords sections rel ev dual uniq cent pin roots diff vert
    rootPin maxT change F K _ _ _ _ _ _ _ W _ _ _ L aL D D' q G H _ _ _ _ a₀ _ _ d dG dH ℓ pair
    art jH s₀ sH inv data γH γG c reg hc iso ht ρ τ S A hr
  obtain ⟨hs, h1, a, ha, h3, hT, hS, E, hi, hp, θ, P, hθ, hP, law⟩ :=
    fibre dual uniq cent pin roots diff vert rootPin maxT change F K W L aL D D' q.toMonoidHom
      G H a₀ d dG dH ℓ pair art jH s₀ sH inv data γH γG c reg hc iso ht hr
  let B := CoverDatum.ofRootSet hT hS
  obtain ⟨cG, cH, eq, gcoord, hcoord, position⟩ := matrices coords sections rel ev D' c.rootDatum
    c.base c.rootDatumH c.baseH ρ τ q c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH a ha
  refine ⟨hs, h1, a, ha, h3, hT, hS, E, hi, hp, θ, P, hθ, hP, cG, cH, eq, gcoord, hcoord, ?_⟩
  intro rG mG rH mH hG hH tr tx tG tH hlabels r u₀ hratio horbit J hJ hJ' g h p hg hh hg' hh'
    M hM hd hpair
  have realize := position rG mG rH mH hG hH tr tx tG tH hlabels r u₀ hratio J hJ hJ' g h hg hh hg' hh'
  have hcov := (covers F K c.torus c.isMaximal.1).2 W q M hM hd
  intro N S₁ Z _ _ _ _ τ₁ f
  refine compare_position param square rel ev hcov law realize ?_ ?_ ?_ f
  · intro z
    rw [hi]
    exact hθ.2 z
  · intro z hz
    rw [hpair, funext hz]
  · intro z hz v
    have hsq : (fun w => AnalyticDual.character τ (z.val w)) = fun w => (rG w / rH w) ^ 2 := by
      funext w
      rw [hz, map_pow, hratio]
    obtain ⟨l, rfl⟩ : ∃ l, B.toCover l = v := QuotientGroup.mk'_surjective B.relations v
    change θ (B.toCover l) ^ 2 = (M z).toMonoidHom (E.rightHom (B.toCover l))
    rw [hθ.1, mul_pow, (mem_rootsOfUnity _ _).mp l.1.property, one_mul, hpair, hsq, hp]
    exact horbit l.2

end Langlands.Endoscopy.Cover
