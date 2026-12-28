import Langlands.Stabilization.Geometric.RegularOrbitTranslationProof
import Langlands.Stabilization.Geometric.UnipotentCoefficientExtractionReduction
import Langlands.Stabilization.Geometric.UnipotentLocalizationProof

/-! # The central Jordan parametrization from translated distribution bases -/

noncomputable section

open CategoryTheory Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}

namespace GlobalCentre

open GlobalCentralTorus.Character

variable (Q : GlobalCentre G)

/-- Translate an ordinary semisimple class, retaining the character condition. -/
def translateSS (z : Q.boundedOutside S) (c : ζ.SS S) : ζ.SS S :=
  ⟨_, Q.translate_mem_semisimpleClasses z c.property⟩

theorem translateSS_mem (z : Q.boundedOutside S) {c d : ζ.SS S}
    (h : d ∈ ζ.stablePart S c) :
    Q.translateSS z d ∈ ζ.stablePart S (Q.translateSS z c) := by
  obtain ⟨x,y,hx,hy,hxy⟩ := h
  exact ⟨_,_,Set.mem_image_of_mem _ hx,Set.mem_image_of_mem _ hy,
    fun v => (Q.localCentre v.val).geometricallyConjugate_mul (Q.rationalAt v.val z.val) (hxy v)⟩

/-- Translation on the stable parts indexing the two distribution bases. -/
def translatePart (z : Q.boundedOutside S) (p : ζ.Part S) : ζ.Part S :=
  blockOf (Q.translateSS z p.property.choose)

theorem translateSS_mem_translatePart (z : Q.boundedOutside S) {c : ζ.SS S} {p : ζ.Part S}
    (hc : c ∈ p.val) : Q.translateSS z c ∈ (Q.translatePart z p).val := by
  apply Q.translateSS_mem
  rw [p.property.choose_spec]
  exact hc

private theorem part_nonempty (p : ζ.Part S) : p.val.Nonempty := by
  obtain ⟨c, hc⟩ := p.property
  obtain ⟨j,x,hx,_⟩ := c.property
  have hm : (⟨j,x.val⟩ : G.Points S) ∈ c.val := hx.symm ▸ Z.mem_orbit _ _ _
  rw [← hc]
  exact ⟨c,_,_,hm,hm,fun _ => MultipleGroup.GeometricallyConjugate.refl _⟩

theorem translatePart_one (p : ζ.Part S) : Q.translatePart 1 p = p := by
  obtain ⟨c,h⟩ := part_nonempty p
  apply part_eq_of_mem _ h
  have he : Q.translateSS 1 c = c := by
    apply Subtype.ext
    change Q.translatePoint S 1 '' c.val = c.val
    simp [Q.translatePoint_one]
  exact he ▸ Q.translateSS_mem_translatePart 1 h

theorem translatePart_mul (z t : Q.boundedOutside S) (p : ζ.Part S) :
    Q.translatePart (z*t) p = Q.translatePart z (Q.translatePart t p) := by
  have he (c : ζ.SS S) : Q.translateSS (z*t) c = Q.translateSS z (Q.translateSS t c) := by
    apply Subtype.ext
    change Q.translatePoint S (z.val*t.val) '' c.val =
      Q.translatePoint S z.val '' (Q.translatePoint S t.val '' c.val)
    rw [Set.image_image]
    simp only [Q.translatePoint_mul]
  obtain ⟨c,h⟩ := part_nonempty p
  apply part_eq_of_mem (Q.translateSS_mem_translatePart (z*t) h)
  rw [he]
  exact Q.translateSS_mem_translatePart z (Q.translateSS_mem_translatePart t h)

theorem mem_kernel_of_fixes_unip (z : Q.boundedOutside S) {p : ζ.Part S}
    (hp : ζ.IsUnipotentPart S p) (h : Q.translatePart z p = p) :
    z ∈ Q.torusKernel Z S := by
  obtain ⟨c,hc,j,hj⟩ := hp
  have hd := Q.translateSS_mem_translatePart z hc
  rw [h] at hd
  have hi := (isUnipotentPart_iff hd).mp ⟨c,hc,j,hj⟩
  have hm : (⟨j,1⟩ : G.Points S) ∈ c.val := hj.symm ▸ Z.mem_orbit _ _ _
  have hn : Q.translatePoint S z.val ⟨j,1⟩ ∈ (Q.translateSS z c).val :=
    Set.mem_image_of_mem _ hm
  obtain ⟨t,ht⟩ := (GlobalCentralTorus.isIdentityClass_iff_mem_range hn).mp hi
  change Z.embedAt S j t = Q.atIndices S j z.val * 1 at ht
  rw [mul_one] at ht
  exact UnipotentLocalization.mem_torusKernel_of_eq Q ht.symm

theorem eq_of_translatePart_eq {z t : Q.BoundedQuotient Z S} {p q : ζ.Part S}
    (hp : ζ.IsUnipotentPart S p) (hq : ζ.IsUnipotentPart S q)
    (h : Q.translatePart (Quotient.out z) p = Q.translatePart (Quotient.out t) q) : z = t := by
  obtain rfl := hp.unique hq
  rw [← QuotientGroup.out_eq' z, ← QuotientGroup.out_eq' t]
  apply QuotientGroup.eq.mpr
  apply Q.mem_kernel_of_fixes_unip _ hp
  rw [Q.translatePart_mul, ← h, ← Q.translatePart_mul, inv_mul_cancel, Q.translatePart_one]

end GlobalCentre

namespace DistributionBasis

variable {Q : GlobalCentre G} {hT : Q.TranslationInvariant Z S T.space}

/-- The bases on each central part are normalized by translation of the
unipotent bases. Only membership in the two ranges is used. -/
structure CentralNormalization (D : DistributionBasis ζ S T) (Q : GlobalCentre G)
    (hT : Q.TranslationInvariant Z S T.space) : Prop where
  ordinary : ∀ (z : Q.BoundedQuotient Z S) (p : ζ.Part S), ζ.IsUnipotentPart S p →
    ∀ i : D.gamma p, ∃ j, ∀ f,
      (D.A (Q.translatePart (Quotient.out z) p) j).val f =
        (D.A p i).val (Q.classTranslate T hT z f)
  extended : ∀ (z : Q.BoundedQuotient Z S) (p : ζ.Part S), ζ.IsUnipotentPart S p →
    ∀ i : D.delta p, ∃ j, ∀ f,
      (D.B (Q.translatePart (Quotient.out z) p) j).val f =
        (D.B p i).val (Q.classTranslate T hT z f)

namespace CentralNormalization

variable (N : D.CentralNormalization Q hT)

def ordinaryLabel (z : Q.BoundedQuotient Z S) (a : D.Γ) : D.Γ :=
  if ha : a ∈ D.Γunip then
    ⟨_,(N.ordinary z _ ((D.mem_Γunip_iff_part a).mp ha) a.2).choose⟩
  else a

def extendedLabel (z : Q.BoundedQuotient Z S) (d : D.ΔE) : D.ΔE :=
  if hd : d ∈ D.ΔEunip then ⟨_,(N.extended z _ hd d.2).choose⟩ else d

theorem ordinary_apply (z : Q.BoundedQuotient Z S) (a : D.Γ) (ha : a ∈ D.Γunip) (f : T.space) :
    D.invariant (N.ordinaryLabel z a) f = D.invariant a (Q.classTranslate T hT z f) := by
  rw [ordinaryLabel, dite_eq_left ha]
  exact (N.ordinary z _ ((D.mem_Γunip_iff_part a).mp ha) a.2).choose_spec f

theorem extended_apply (z : Q.BoundedQuotient Z S) (d : D.ΔE) (hd : d ∈ D.ΔEunip) (f : T.space) :
    D.endoscopic (N.extendedLabel z d) f = D.endoscopic d (Q.classTranslate T hT z f) := by
  rw [extendedLabel, dite_eq_left hd]
  exact (N.extended z _ hd d.2).choose_spec f

/-- The same translated label determines the central class by its part,
then determines the unipotent label by inverse translation of tests. -/
def jordan : D.CentralJordan Q hT where
  translate := N.ordinaryLabel
  translateE := N.extendedLabel
  invariant_translate z a f ha := N.ordinary_apply z a ha f
  endoscopic_translateE z d f hd := N.extended_apply z d hd f
  translate_injective z t a b ha hb h := by
    have he : z = t := by
      rw [ordinaryLabel, ordinaryLabel, dite_eq_left ha, dite_eq_left hb] at h
      exact Q.eq_of_translatePart_eq ((D.mem_Γunip_iff_part a).mp ha)
        ((D.mem_Γunip_iff_part b).mp hb) (congrArg Sigma.fst h)
    subst t
    refine ⟨rfl,D.invariant_injOn_unip ha hb ?_⟩
    ext f
    have e := congrArg (fun c => D.invariant c (Q.translateTest T hT (Quotient.out z)⁻¹ f)) h
    simpa only [N.ordinary_apply z a ha,N.ordinary_apply z b hb,
      GlobalCentre.classTranslate_translateTest_inv] using e
  translateE_injective z t a b ha hb h := by
    have he : z = t := by
      rw [extendedLabel, extendedLabel, dite_eq_left ha, dite_eq_left hb] at h
      exact Q.eq_of_translatePart_eq (p := a.1) (q := b.1) ha hb (congrArg Sigma.fst h)
    subst t
    refine ⟨rfl,D.endoscopic_injOn_unip ((D.mem_ΔEunipSupport_iff_part a).mpr ha)
      ((D.mem_ΔEunipSupport_iff_part b).mpr hb) ?_⟩
    ext f
    have e := congrArg (fun c => D.endoscopic c (Q.translateTest T hT (Quotient.out z)⁻¹ f)) h
    simpa only [N.extended_apply z a ha,N.extended_apply z b hb,
      GlobalCentre.classTranslate_translateTest_inv] using e

end CentralNormalization
end DistributionBasis
end Langlands.Stabilization.Geometric
