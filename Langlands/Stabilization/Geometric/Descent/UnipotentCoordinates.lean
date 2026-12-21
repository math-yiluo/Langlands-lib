import Langlands.Stabilization.Geometric.Descent.UnipotentBlocks

/-! # A unique unipotent block and its coordinates on the test dual -/

noncomputable section

open CategoryTheory Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}

namespace GlobalCentralTorus.Character

/-- The identity lifts in any two components are geometrically conjugate. -/
theorem mem_stablePart_of_identity {c d : ζ.SS S}
    (hc : Z.IsIdentityClass (Z.domain S) c.val) (hd : Z.IsIdentityClass (Z.domain S) d.val) :
    d ∈ ζ.stablePart S c := by
  obtain ⟨i, hi⟩ := hc
  obtain ⟨j, hj⟩ := hd
  refine ⟨⟨i, 1⟩, ⟨j, 1⟩, ?_, ?_, ?_⟩
  · rw [hi]
    exact ⟨1, 1, by simp⟩
  · rw [hj]
    exact ⟨1, 1, by simp⟩
  · intro v f _
    simp only [Pi.one_apply, MonObj.comp_one, map_one]
    exact IsConj.refl _

/-- Every unipotent part consists of all the identity classes. -/
theorem IsUnipotentPart.mem_iff {p : ζ.Part S} (h : ζ.IsUnipotentPart S p) (c : ζ.SS S) :
    c ∈ p.val ↔ Z.IsIdentityClass (Z.domain S) c.val := by
  refine ⟨fun hc => (isUnipotentPart_iff hc).mp h, ?_⟩
  obtain ⟨b, hb⟩ := p.property
  obtain ⟨d, hd, h'⟩ := h
  rw [← hb] at hd ⊢
  exact mem_stablePart_of_identity ((identity_iff_of_mem_stablePart hd).mpr h')

theorem IsUnipotentPart.unique {p q : ζ.Part S} (hp : ζ.IsUnipotentPart S p)
    (hq : ζ.IsUnipotentPart S q) : p = q :=
  Subtype.ext (Set.ext fun c => (hp.mem_iff c).trans (hq.mem_iff c).symm)

end GlobalCentralTorus.Character

namespace DistributionBasis

variable {T : GeometricTests ζ S} (D : DistributionBasis ζ S T)

/-- The full unipotent subspace is the entire space of this one part. -/
theorem Dunip_eq_U {p : ζ.Part S} (hp : ζ.IsUnipotentPart S p) : D.Dunip = D.U p := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨q, a⟩, ha, rfl⟩
    have he : p = q := hp.unique ((D.mem_Γunip_iff_part ⟨q, a⟩).mp ha)
    subst q
    exact (D.A p a).property
  · intro d hd
    exact D.unipPart_le p (show (⟨d, hd⟩ : D.U p) ∈ D.unipPart p from by
      rw [D.unipPart_eq_top hp]
      exact Submodule.mem_top)

theorem invariant_injOn_unip : Set.InjOn D.invariant D.Γunip := by
  rintro ⟨p, a⟩ ha ⟨q, b⟩ hb h
  have he : p = q := ((D.mem_Γunip_iff_part _).mp ha).unique ((D.mem_Γunip_iff_part _).mp hb)
  subst q
  exact congrArg (Sigma.mk p) ((D.A p).injective (Subtype.ext h))

theorem endoscopic_injOn_unip : Set.InjOn D.endoscopic D.ΔEunipSupport := by
  rintro ⟨p, a⟩ ha ⟨q, b⟩ hb h
  have he : p = q := ((D.mem_ΔEunipSupport_iff_part _).mp ha).unique
    ((D.mem_ΔEunipSupport_iff_part _).mp hb)
  subst q
  exact congrArg (Sigma.mk p) ((D.B p).injective (Subtype.ext h))

/-- Realize the invariant unipotent indices as distinct linear forms. -/
def invariantUnip : ↥D.Γunip ↪ (T.space →ₗ[ℂ] ℂ) where
  toFun a := D.invariant a.val
  inj' a b h := Subtype.ext (D.invariant_injOn_unip a.property b.property h)

/-- Realize the stable unipotent indices as distinct linear forms. -/
def stableUnip : ↥D.Δunip ↪ (T.space →ₗ[ℂ] ℂ) where
  toFun b := D.endoscopic b.val
  inj' a b h := Subtype.ext (D.endoscopic_injOn_unip a.property.1 b.property.1 h)

end DistributionBasis
end Langlands.Stabilization.Geometric
