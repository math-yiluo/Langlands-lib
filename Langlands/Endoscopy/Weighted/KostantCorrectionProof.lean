import Langlands.Endoscopy.Weighted.KostantCorrectionSimple

/-! # Weyl transition and descent for normalized Kostant lifts -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

set_option maxHeartbeats 1000000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}

namespace KostantTransition

/-- The same characteristic map works at every source of a transporter to `Y`. -/
private theorem value_of_lift {H H' Y : Additive (lieKernel G k)}
    {g : Lie.AffinePoints G k} (hY : IsKostantValue p H Y)
    (hg : IsNormalizedKostantLift p H' Y g) : IsKostantValue p H' Y := by
  obtain ⟨hslice, χ, hχ, -⟩ := hY
  refine ⟨hslice, χ, hχ, ?_⟩
  rw [← hg.1, hχ.adjoint_eq]

private theorem empty_correction (r : KostantRootMaps p c) (z : RegularCartan p) :
    r.correction z 1 [] = 1 := by
  simp only [KostantRootMaps.correction, cartanCorrection, roots_one, Finset.prod_empty,
    MonObj.one_comp, List.map_nil, List.prod_nil, mul_one]

/-- Append one letter at a time, keeping both the Cartan coordinates and
the whole normalized transporter. -/
private theorem normalized_word (r : KostantRootMaps p c)
    (hc : GoodCharacteristic k p.base) (hpr : IsPrincipalExpansion p c)
    (z : RegularCartan p) (Y : Additive (lieKernel G k)) (hY : IsKostantValue p z.vector Y)
    (C : Lie.AffinePoints G k) (hC : IsNormalizedKostantLift p z.vector Y C)
    (L : List p.base.support) (hL : IsReducedSimpleWord p (simpleWord p L) L) :
    ∃ z' : RegularCartan p, z'.x = z.x.comp (toralAction k p.rootDatum (simpleWord p L)) ∧
      IsNormalizedKostantLift p z'.vector Y (C * r.correction z (simpleWord p L) L) := by
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨z, ?_, ?_⟩
    · apply AlgHom.ext
      intro f
      rw [show simpleWord p [] = 1 from rfl, map_one, AlgHom.comp_apply, AlgHom.one_apply]
    · rwa [show simpleWord p [] = 1 from rfl, empty_correction, mul_one]
  | append_singleton L a ih =>
    obtain ⟨hpre, ha⟩ := reduced_snoc p L a hL
    obtain ⟨z', hx, h⟩ := ih hpre
    obtain ⟨z'', hx', h'⟩ := simple_step r hc hpr a z' Y (value_of_lift hY h) _ h
    refine ⟨z'', ?_, ?_⟩
    · rw [hx', hx, word_snoc, map_mul]
      apply AlgHom.ext
      intro f
      simp only [AlgHom.comp_apply, AlgHom.mul_apply]
    · rwa [correction_step r hc L a ha z z' hx, ← mul_assoc]

/-- Toral coordinates determine the translated source, hence also the normalized lift. -/
private theorem compare_lifts (hc : GoodCharacteristic k p.base)
    {z z' : RegularCartan p} {w : p.rootDatum.weylGroup}
    {H' Y : Additive (lieKernel G k)} {C C' m : Lie.AffinePoints G k}
    (hx : z'.x = z.x.comp (toralAction k p.rootDatum w))
    (h : IsNormalizedKostantLift p z'.vector Y (C * m))
    (ht : IsCartanTranslate z w H') (h' : IsNormalizedKostantLift p H' Y C') :
    C⁻¹ * C' = m := by
  obtain ⟨z'', hx'', rfl⟩ := ht
  rw [vector_eq (hx''.trans hx.symm)] at h'
  rw [IsNormalizedKostantLift.unique hc h' h, inv_mul_cancel_left]

/-- An action preserving the two unipotent groups transports the normalization. -/
private theorem smul_lift {H Y : Additive (lieKernel G k)} {C : Lie.AffinePoints G k}
    (hC : IsNormalizedKostantLift p H Y C)
    {Γ : Type v} [Group Γ] [MulDistribMulAction Γ (Lie.AffinePoints G k)]
    [MulAction Γ (Additive (lieKernel G k))] (σ : Γ) (hY : σ • Y = Y)
    (had : ∀ g H, σ • adjoint G k g H = adjoint G k (σ • g) (σ • H))
    (hp : ∀ g ∈ kostantUPlus p, σ • g ∈ kostantUPlus p)
    (hm : ∀ g ∈ kostantUMinus p, σ • g ∈ kostantUMinus p) :
    IsNormalizedKostantLift p (σ • H) Y (σ • C) := by
  obtain ⟨h, u, hu, v, hv, e⟩ := hC
  refine ⟨by rw [← had, h, hY], σ • u, hp u hu, σ • v, hm v hv, ?_⟩
  rw [e, smul_mul']

end KostantTransition

open KostantTransition

/-- The same normalized lift satisfies the transition formula for all
reduced expressions and all compatible descent actions. -/
theorem kostantCorrection : KostantCorrectionStatement.{u,v} := by
  intro k _ G _ p hc c hpr r z Y hY
  obtain ⟨C, hC, -⟩ := ((kostantBigCell k G p hc z).2 Y hY).2
  refine ⟨C, hC, fun w => ⟨reduced_exists p w, ?_⟩⟩
  intro L hL
  obtain rfl := hL.1
  obtain ⟨z', hx, h⟩ := normalized_word r hc hpr z Y hY C hC L hL
  refine ⟨fun _ ht _ h' => compare_lifts hc hx h ht h', ?_⟩
  intro Γ _ _ _ σ hσ had hp hm ht
  exact compare_lifts hc hx h ht (smul_lift hC σ hσ had hp hm)

end Langlands.Endoscopy.Weighted
