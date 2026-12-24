import Langlands.Endoscopy.Weighted.AmbientCharacter

/-! # Restriction of abelianization along an inclusion of tori -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.AbelianLift.Inclusion
open Principal StableOrbit TwistedConjugacy LocalDuality

variable {Γ U V G₀ Gsc Gbar : Type*} [Group Γ] [CommGroup U] [CommGroup V]
  [Group G₀] [Group Gsc] [Group Gbar] [MulDistribMulAction Γ Gsc]
  {C : TorusComplex Γ U V} {π : Gsc →* Gbar}
  {S R Y A V₀ H : Type*} [TopologicalSpace Γ] [Group R] [Group S]
  [MulDistribMulAction Γ S] [MulAction Γ Y] [MulAction S Y] [SMulDistribClass Γ S Y]
  {x : MulAction.fixedPoints Γ Y} [CommGroup A] [MulDistribMulAction Γ A] [CommGroup V₀]
  [Group H] [MulDistribMulAction Γ H] {d : LieOrbitFactor S x A} {l : RationalLifts Γ S R}
  {E : TorusComplex Γ A V₀} (M : AbelianLift d l E H) (F : TorusAbelianization C G₀ π)
  (i : R →* G₀) (f : S →* Gsc)

private theorem factors {L T J : Type*} [Group L] [Group T] [Group J] (g : L →* J) (t : T →* J)
    (ht : Function.Injective t) (hg : ∀ a, g a ∈ t.range) :
    ∃ p : L →* T, ∀ a, t (p a) = g a := by
  choose p hp using hg
  exact ⟨MonoidHom.mk' p (fun a b => ht (by rw [hp, map_mul, map_mul, hp, hp])), hp⟩

/-- The two maps of stabilizers follow from the covering square and the
    inclusion in the ambient torus downstairs. -/
theorem exists_of_torus [MulDistribMulAction Γ Gbar]
    (j : H →* Gbar) (hf : ∀ (σ : Γ) s, f (σ • s) = σ • f s)
    (hj : ∀ (σ : Γ) h, j (σ • h) = σ • j h)
    (hrat : ∀ a, F.rat (i a) = j (M.rat a)) (hsq : ∀ s, π (f s) = j (M.sc s))
    (he : ∀ σ v, F.torus (C.act₁ σ v) = σ • F.torus v)
    (ht : ∀ v, j (M.torus v) ∈ F.torus.range)
    (hl : ∀ a, E.regular a → IsLocallyConstant a)
    (hr : ∀ a, IsLocallyConstant a → C.regular a) :
    ∃ e : M.Inclusion F i f, e.inc = j := by
  obtain ⟨p₁, hp₁⟩ := factors (j.comp M.torus) F.torus F.faithful ht
  change ∀ v, F.torus (p₁ v) = j (M.torus v) at hp₁
  let g := f.comp ((isotropy _ _).subtype.comp d.e.symm.toMonoidHom)
  have hg (t : isotropy S x) : g (d.e t) = f t.val := by
    change f (d.e.symm (d.e t)).val = _
    rw [d.e.symm_apply_apply]
  have hcov (a : A) : π (g a) = F.torus (p₁ (E.d a)) := by
    obtain ⟨t, rfl⟩ := d.e.surjective a
    rw [hg, hsq, hp₁, M.cover]
  obtain ⟨p₀, hp₀⟩ := factors g F.sc F.injective (fun a => F.preimage _ _ (hcov a))
  have hsc (t : isotropy S x) : F.sc (p₀ (d.e t)) = f t.val := (hp₀ _).trans (hg t)
  refine ⟨⟨j, ⟨p₀, p₁, ?_, ?_, ?_, ?_⟩, hf, hrat, hsq, hp₁, hsc⟩, rfl⟩
  · intro σ a
    obtain ⟨t, rfl⟩ := d.e.surjective a
    apply F.injective
    rw [M.action, ← d.he, hsc, F.equivariant, hsc]
    exact hf σ t.val
  · intro σ v
    apply F.faithful
    rw [hp₁, M.eqv, hj, he, hp₁]
  · intro a
    apply F.faithful
    rw [F.cover, hp₀, hcov]
  · exact fun a ha => hr _ ((hl a ha).comp p₀)

/-- Restrict the ambient torus coordinates along the given embedding.
    Retain the equality of the resulting group map with that embedding. -/
def ofTorus [MulDistribMulAction Γ Gbar]
    (j : H →* Gbar) (hf : ∀ (σ : Γ) s, f (σ • s) = σ • f s)
    (hj : ∀ (σ : Γ) h, j (σ • h) = σ • j h)
    (hrat : ∀ a, F.rat (i a) = j (M.rat a)) (hsq : ∀ s, π (f s) = j (M.sc s))
    (he : ∀ σ v, F.torus (C.act₁ σ v) = σ • F.torus v)
    (ht : ∀ v, j (M.torus v) ∈ F.torus.range)
    (hl : ∀ a, E.regular a → IsLocallyConstant a)
    (hr : ∀ a, IsLocallyConstant a → C.regular a) :
    {e : M.Inclusion F i f // e.inc = j} :=
  Classical.indefiniteDescription _ (exists_of_torus M F i f j hf hj hrat hsq he ht hl hr)

variable {M F i f}

/-- For fixed embeddings of the groups there is no remaining choice of
    maps on the two tori. -/
theorem map_unique (e e' : M.Inclusion F i f) (h : e.inc = e'.inc) : e.p = e'.p := by
  have h₀ : e.p.f₀ = e'.p.f₀ := by
    apply MonoidHom.ext
    intro a
    obtain ⟨t, rfl⟩ := d.e.surjective a
    exact F.injective ((e.stabilizer t).trans (e'.stabilizer t).symm)
  have h₁ : e.p.f₁ = e'.p.f₁ := by
    apply MonoidHom.ext
    intro v
    apply F.faithful
    rw [e.torus, e'.torus, h]
  suffices ∀ p q : E.Map C, p.f₀ = q.f₀ → p.f₁ = q.f₁ → p = q from this _ _ h₀ h₁
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ rfl rfl
  rfl

/-- With common simply connected torus coordinates the degree-zero map
    is the kernel map of the twisted comparison. -/
theorem eq_kernel {V' J X' : Type*} [CommGroup V'] [Group J] [MulAction Γ X']
    {C' : TorusComplex Γ U V'} {B : TwistedSpace J X'} {ρ : Gsc →* J}
    {T : PinnedTorus C' B ρ} (k : OrbitEmbedding d T)
    (e : M.Inclusion F i k.incl) (h : F.sc = T.sc) : e.p.f₀ = k.j.incl := by
  apply MonoidHom.ext
  intro a
  obtain ⟨t, rfl⟩ := d.e.surjective a
  apply F.injective
  rw [e.stabilizer, h, k.restrict]

end Langlands.Endoscopy.Weighted.AbelianLift.Inclusion
