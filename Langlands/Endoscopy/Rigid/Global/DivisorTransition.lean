import Langlands.Endoscopy.Rigid.Global.PlaceDivisors

/-! # Transition on rigid cocharacters

The section map of Kaletha, *Global rigid inner forms*, Lemma 3.7.1.
Equivariance up to the kernel of the coefficient action suffices.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.CocharacterData

open Finsupp

universe u v w w' w''

variable {Γ : Type u} [Group Γ] {Y : Type v} [AddCommGroup Y]
  {X : Type w} {X' : Type w'} {X'' : Type w''} (C : CocharacterData Γ Y)

/-- Change of positions leaves the total coefficient unchanged. -/
theorem degree_mapDomain (s : X → X') (f : X →₀ Y) : degree (mapDomain s f) = degree f := by
  have h : ∑ x ∈ f.support, single x (f x) = f := f.sum_single
  change degree (lmapDomain Y ℤ s f) = degree f
  rw [← h, map_sum, map_sum, map_sum]
  simp only [lmapDomain_apply, mapDomain_single, degree_single]

theorem mapDomain_mem_numerator {D : Set X} {D' : Set X'} (s : X → X') (hs : Set.MapsTo s D D')
    {f : X →₀ Y} (hf : f ∈ C.numerator D) : mapDomain s f ∈ C.numerator D' := by
  refine (C.mem_numerator).mpr ⟨(degree_mapDomain s f).trans hf.1, ?_⟩
  change lmapDomain Y ℤ s f ∈ C.supportedMod D'
  have h : ∑ x ∈ f.support, single x (f x) = f := f.sum_single
  rw [← h, map_sum]
  refine Submodule.sum_mem _ fun x _ => ?_
  rw [lmapDomain_apply, mapDomain_single]
  by_cases hx : x ∈ D
  · intro z hz
    rw [single_eq_of_ne (show z ≠ s x from fun e => hz (e.symm ▸ hs hx))]
    exact C.inner.zero_mem
  · exact C.single_mem_supportedMod D' _ _ (hf.2 x hx)

variable [MulAction Γ X] [MulAction Γ X'] [MulAction Γ X'']

/-- Two positions connected by the kernel of the representation. -/
def SameFiber (x z : X) : Prop := ∃ κ : Γ, C.act κ = 1 ∧ κ • x = z

theorem SameFiber.single_eq {C : CocharacterData Γ Y} {x z : X} (h : C.SameFiber x z)
    {y : Y} (hy : y ∈ C.inner) :
    (C.relations X).mkQ (single x y) = (C.relations X).mkQ (single z y) := by
  obtain ⟨κ, hk, rfl⟩ := h
  have he : C.act κ y = y := by rw [hk]; rfl
  apply Eq.symm
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  simpa only [delta_apply, he] using C.fixed_mem κ x y hy he

/-- A section of a map of sets of places need only commute with translation
up to a change in the kernel of the cocharacter action. -/
def RespectsAction (s : X → X') : Prop :=
  ∀ (σ : Γ) (x : X), C.SameFiber (σ • s x) (s (σ • x))

theorem respectsAction_id : C.RespectsAction (id : X → X) :=
  fun _ _ => ⟨1, map_one _, one_smul _ _⟩

theorem RespectsAction.comp {C : CocharacterData Γ Y} {s : X → X'} {t : X' → X''}
    (ht : C.RespectsAction t) (hs : C.RespectsAction s) : C.RespectsAction (t ∘ s) := by
  intro σ x
  obtain ⟨κ, hk, he⟩ := hs σ x
  obtain ⟨τ, htau, he'⟩ := ht (κ * σ) (s x)
  refine ⟨τ * κ, by rw [map_mul, htau, hk, one_mul], ?_⟩
  rw [mul_smul κ σ (s x), he] at he'
  rw [Function.comp_apply, Function.comp_apply, mul_smul, ← mul_smul κ, he']

variable {C} {s t : X → X'} {D : Set X} {D' : Set X'} {D'' : Set X''}

theorem RespectsAction.map_delta (h : C.RespectsAction s) (σ : Γ) (x : X) (y : Y)
    (hy : y ∈ C.inner) :
    (C.relations X').mkQ (lmapDomain Y ℤ s (C.delta σ x y)) =
      (C.relations X').mkQ (C.delta σ (s x) y) := by
  rw [delta_apply, delta_apply, map_sub, lmapDomain_apply, mapDomain_single,
    lmapDomain_apply, mapDomain_single, map_sub, map_sub, (h σ x).single_eq (C.stable σ y hy)]

theorem RespectsAction.map_relations (h : C.RespectsAction s) :
    C.relations X ≤ (C.relations X').comap (lmapDomain Y ℤ s) := by
  apply Submodule.span_le.mpr
  rintro d ⟨σ, x, y, hy, hd⟩
  change lmapDomain Y ℤ s d ∈ C.relations X'
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  rcases hd with ⟨z, rfl⟩ | ⟨he, rfl⟩
  · rw [map_sub, map_sub, h.map_delta σ x y hy, h.map_delta σ z y hy, ← map_sub,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact C.pair_mem _ _ _ _ hy
  · rw [h.map_delta σ x y hy, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact C.fixed_mem _ _ _ hy he

/-- The transition sending a divisor to its direct image along a section. -/
def shriek (hs : C.RespectsAction s) (hd : Set.MapsTo s D D') :
    C.plus D →ₗ[ℤ] C.plus D' :=
  (((C.relations X).mapQ (C.relations X') (lmapDomain Y ℤ s) hs.map_relations).comp
    (C.plus D).subtype).codRestrict _ (by
      rintro ⟨_, f, hf, rfl⟩
      exact ⟨mapDomain s f, C.mapDomain_mem_numerator s hd hf, rfl⟩)

/-- Constructor in the submodule realization of the quotient. -/
def divisorClass (C : CocharacterData Γ Y) (D : Set X) (f : X →₀ Y) (hf : f ∈ C.numerator D) :
    C.plus D := ⟨(C.relations X).mkQ f, f, hf, rfl⟩

theorem shriek_class (hs : C.RespectsAction s) (hd : Set.MapsTo s D D')
    (f : X →₀ Y) (hf : f ∈ C.numerator D) :
    shriek hs hd (C.divisorClass D f hf) = C.divisorClass D' (mapDomain s f)
      (C.mapDomain_mem_numerator s hd hf) := rfl

theorem shriek_eq (hs : C.RespectsAction s) (hd : Set.MapsTo s D D')
    (ht : C.RespectsAction t) (he : Set.MapsTo t D D') (hD : Set.EqOn s t D)
    (h : ∀ x, C.SameFiber (s x) (t x)) : shriek hs hd = shriek ht he := by
  apply LinearMap.ext
  rintro ⟨_, f, hf, rfl⟩
  apply Subtype.ext
  change (C.relations X').mkQ (lmapDomain Y ℤ s f) = (C.relations X').mkQ (lmapDomain Y ℤ t f)
  have hsum : ∑ x ∈ f.support, single x (f x) = f := f.sum_single
  rw [← hsum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [lmapDomain_apply, mapDomain_single]
  by_cases hx : x ∈ D
  · rw [hD hx]
  · exact (h x).single_eq (hf.2 x hx)

theorem shriek_comp {r : X' → X''} (hr : C.RespectsAction r) (he : Set.MapsTo r D' D'')
    (hs : C.RespectsAction s) (hd : Set.MapsTo s D D') :
    (shriek hr he).comp (shriek hs hd) = shriek (hr.comp hs) (he.comp hd) := by
  apply LinearMap.ext
  rintro ⟨_, f, hf, rfl⟩
  apply Subtype.ext
  change (C.relations X'').mkQ (mapDomain r (mapDomain s f)) =
    (C.relations X'').mkQ (mapDomain (r ∘ s) f)
  rw [mapDomain_comp]

theorem shriek_id : shriek (C.respectsAction_id (X := X)) (Set.mapsTo_id D) = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨_, f, hf, rfl⟩
  apply Subtype.ext
  change (C.relations X).mkQ (mapDomain id f) = (C.relations X).mkQ f
  rw [mapDomain_id]

/-- Restriction of a homomorphism to torsion. -/
def onTorsion {A B : Type*} [AddCommGroup A] [AddCommGroup B] (g : A →ₗ[ℤ] B) :
    Submodule.torsion ℤ A →ₗ[ℤ] Submodule.torsion ℤ B :=
  (g.comp (Submodule.torsion ℤ A).subtype).codRestrict _ (by
    rintro ⟨x, n, hn⟩
    refine ⟨n, ?_⟩
    change (n.val : ℤ) • g x = 0
    rw [← map_smul, show (n.val : ℤ) • x = 0 from hn, map_zero])

/-- Transition on the torsion groups in the direct system. -/
def shriekTor (hs : C.RespectsAction s) (hd : Set.MapsTo s D D') :
    C.PlusTor D →ₗ[ℤ] C.PlusTor D' := onTorsion (shriek hs hd)

end Langlands.Endoscopy.Rigid.Global.CocharacterData
