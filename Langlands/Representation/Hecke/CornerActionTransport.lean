import Langlands.Representation.Hecke.CornerTransport
import Langlands.Representation.Smooth.SmoothPart.BasicProof

/-!
# Transport of the Hecke action on fixed smooth vectors along an isomorphism of groups

Let `e : G ≃ₜ* H` be an isomorphism of topological groups carrying a Haar measure `μ` of `G` to
a Haar measure `ν` of `H`, and let `K ≤ G` and `L ≤ H` be compact open subgroups that correspond
under `e`. For a representation `ρ` of `G` on `V`, the representation `ρ ∘ e⁻¹` of `H` has the
same smooth vectors and the vectors fixed by `L` are the vectors fixed by `K`; an element `h` of
the Hecke algebra of `L` acts on them as its pullback along `e` acts for `ρ`. See the paired
Markdown.
-/

noncomputable section

namespace Langlands.Hecke

open HarmonicAnalysis MeasureTheory MeasureTheory.Measure

universe uG uH uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- A smooth vector of `ρ ∘ e⁻¹` is a smooth vector of `ρ`. -/
theorem mem_smoothVectors_of_comp_symm (e : G ≃ₜ* H) (ρ : Representation ℂ G V) {v : V}
    (hv : v ∈ smoothVectors (ρ.comp e.symm.toMonoidHom)) : v ∈ smoothVectors ρ := by
  obtain ⟨M, hM⟩ := hv
  refine ⟨M.comap e.toMonoidHom e.continuous, fun k => ?_⟩
  have h := hM ⟨e (k : G), k.property⟩
  change ρ (e.symm (e (k : G))) v = v at h
  rwa [e.symm_apply_apply] at h

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- A smooth vector of `ρ` is a smooth vector of `ρ ∘ e⁻¹`. -/
theorem mem_smoothVectors_comp_symm (e : G ≃ₜ* H) (ρ : Representation ℂ G V) {v : V}
    (hv : v ∈ smoothVectors ρ) : v ∈ smoothVectors (ρ.comp e.symm.toMonoidHom) := by
  obtain ⟨M, hM⟩ := hv
  refine ⟨M.comap e.symm.toMonoidHom e.symm.continuous, fun k => ?_⟩
  exact hM ⟨e.symm (k : H), k.property⟩

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H] in
/-- The identity of `V` as an intertwining map from the smooth part of `ρ ∘ e⁻¹`, restricted to
`G` along `e`, to the smooth part of `ρ`. -/
def smoothPartCompSymmIntertwiner (e : G ≃ₜ* H) (ρ : Representation ℂ G V) :
    Representation.IntertwiningMap
      ((smoothPart (ρ.comp e.symm.toMonoidHom)).comp e.toMonoidHom) (smoothPart ρ) where
  toLinearMap :=
    ((smoothVectors (ρ.comp e.symm.toMonoidHom)).subtype).codRestrict (smoothVectors ρ)
      (fun v => mem_smoothVectors_of_comp_symm e ρ v.property)
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ρ (e.symm (e g)) (v : V) = ρ g (v : V)
    rw [e.symm_apply_apply]

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H] in
@[simp]
theorem smoothPartCompSymmIntertwiner_apply (e : G ≃ₜ* H) (ρ : Representation ℂ G V)
    (v : smoothVectors (ρ.comp e.symm.toMonoidHom)) :
    ((smoothPartCompSymmIntertwiner e ρ v : smoothVectors ρ) : V) = (v : V) := rfl

variable (e : G ≃ₜ* H) (μ : Measure G) (ν : Measure H) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
  (he : MeasurePreserving e μ ν)
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  (L : OpenSubgroup H) (hL : IsCompact (L : Set H)) (hKL : ∀ x : G, x ∈ K ↔ e x ∈ L)
  (ρ : Representation ℂ G V)

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H] in
include hKL in
/-- A vector of the smooth part of `ρ ∘ e⁻¹` fixed by `L` is a vector of the smooth part of `ρ`
fixed by `K`. -/
theorem exists_fixedVector_of_comp_symm
    (y : fixedVectors (smoothPart (ρ.comp e.symm.toMonoidHom)) L.toSubgroup) :
    ∃ x : fixedVectors (smoothPart ρ) K.toSubgroup,
      ((x : smoothVectors ρ) : V) =
        ((y : smoothVectors (ρ.comp e.symm.toMonoidHom)) : V) := by
  have hfix : ∀ k : K, ρ (k : G) ((y : smoothVectors (ρ.comp e.symm.toMonoidHom)) : V) =
      ((y : smoothVectors (ρ.comp e.symm.toMonoidHom)) : V) := fun k => by
    have h := congrArg Subtype.val (y.property ⟨e (k : G), (hKL k).mp k.property⟩)
    change ρ (e.symm (e (k : G))) ((y : smoothVectors (ρ.comp e.symm.toMonoidHom)) : V) = _ at h
    rwa [e.symm_apply_apply] at h
  exact ⟨⟨⟨_, ⟨K, hfix⟩⟩, fun k => Subtype.ext (hfix k)⟩, rfl⟩

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H] in
include hKL in
/-- A vector of the smooth part of `ρ` fixed by `K` is a vector of the smooth part of `ρ ∘ e⁻¹`
fixed by `L`. -/
theorem exists_fixedVector_comp_symm
    (x : fixedVectors (smoothPart ρ) K.toSubgroup) :
    ∃ y : fixedVectors (smoothPart (ρ.comp e.symm.toMonoidHom)) L.toSubgroup,
      ((y : smoothVectors (ρ.comp e.symm.toMonoidHom)) : V) =
        ((x : smoothVectors ρ) : V) := by
  have hfix : ∀ l : L, ρ (e.symm (l : H)) ((x : smoothVectors ρ) : V) =
      ((x : smoothVectors ρ) : V) := fun l => by
    have hl : e.symm (l : H) ∈ K := by
      rw [hKL, e.apply_symm_apply]
      exact l.property
    exact congrArg Subtype.val (x.property ⟨e.symm (l : H), hl⟩)
  exact ⟨⟨⟨_, ⟨L, hfix⟩⟩, fun l => Subtype.ext (hfix l)⟩, rfl⟩

/-- **Transport of the Hecke action.** An element `h` of the Hecke algebra of `L ≤ H` acts on a
vector of the smooth part of `ρ ∘ e⁻¹` fixed by `L` as the pullback of `h` along `e` acts on the
same vector, regarded as a vector of the smooth part of `ρ` fixed by `K`. -/
theorem cornerAction_smoothPart_comp_symm (h : HeckeAlgebra.Corner ν L hL)
    (y : fixedVectors (smoothPart (ρ.comp e.symm.toMonoidHom)) L.toSubgroup)
    (x : fixedVectors (smoothPart ρ) K.toSubgroup)
    (hxy : ((x : smoothVectors ρ) : V) =
      ((y : smoothVectors (ρ.comp e.symm.toMonoidHom)) : V)) :
    (((cornerAction ν (smoothPart (ρ.comp e.symm.toMonoidHom))
        (isSmooth_smoothPart (ρ.comp e.symm.toMonoidHom)) L hL h y :
          fixedVectors (smoothPart (ρ.comp e.symm.toMonoidHom)) L.toSubgroup) :
        smoothVectors (ρ.comp e.symm.toMonoidHom)) : V) =
      (((cornerAction μ (smoothPart ρ) (isSmooth_smoothPart ρ) K hK
        (HeckeAlgebra.Corner.pullback e μ ν K hK L hL he hKL h) x :
          fixedVectors (smoothPart ρ) K.toSubgroup) : smoothVectors ρ) : V) := by
  have hsm : IsSmooth ((smoothPart (ρ.comp e.symm.toMonoidHom)).comp e.toMonoidHom) := by
    intro v
    obtain ⟨M, hM⟩ := isSmooth_smoothPart (ρ.comp e.symm.toMonoidHom) v
    exact ⟨M.comap e.toMonoidHom e.continuous, fun k => hM ⟨e (k : G), k.property⟩⟩
  have h1 := integratedAction_pullback e μ ν he (smoothPart (ρ.comp e.symm.toMonoidHom))
    (isSmooth_smoothPart (ρ.comp e.symm.toMonoidHom)) hsm
    (HeckeAlgebra.Corner.toHeckeAlgebra ν L hL h : SchwartzBruhat H)
    (y : smoothVectors (ρ.comp e.symm.toMonoidHom))
  have h2 := integratedAction_intertwiner μ hsm (isSmooth_smoothPart ρ)
    (smoothPartCompSymmIntertwiner e ρ)
    (TestFunction.pullback e.toHomeomorph (HeckeAlgebra.Corner.toHeckeAlgebra ν L hL h))
    (y : smoothVectors (ρ.comp e.symm.toMonoidHom))
  have hx : smoothPartCompSymmIntertwiner e ρ (y : smoothVectors (ρ.comp e.symm.toMonoidHom)) =
      (x : smoothVectors ρ) := Subtype.ext hxy.symm
  rw [hx] at h2
  have h3 := congrArg (Subtype.val : smoothVectors ρ → V) h2
  rw [h1] at h3
  exact h3

/-- **Transport of a Hecke character on a subspace.** Let `W` be a subspace of `V` that contains
a nonzero vector of the smooth part of `ρ` fixed by `K`, and on whose such vectors the Hecke
algebra of `K` acts by the character `χ`. Then `W` contains a nonzero vector of the smooth part
of `ρ ∘ e⁻¹` fixed by `L`, and the Hecke algebra of `L` acts on such vectors of `W` by the
composition of `χ` with the pullback along `e`. -/
theorem cornerCharacterOn_comp_symm (W : Submodule ℂ V)
    (χ : HeckeAlgebra.Corner μ K hK →ₐ[ℂ] ℂ)
    (hex : ∃ x : fixedVectors (smoothPart ρ) K.toSubgroup,
      ((x : smoothVectors ρ) : V) ∈ W ∧ x ≠ 0)
    (hact : ∀ (h : HeckeAlgebra.Corner μ K hK) (x : fixedVectors (smoothPart ρ) K.toSubgroup),
      ((x : smoothVectors ρ) : V) ∈ W →
        cornerAction μ (smoothPart ρ) (isSmooth_smoothPart ρ) K hK h x = χ h • x) :
    (∃ y : fixedVectors (smoothPart (ρ.comp e.symm.toMonoidHom)) L.toSubgroup,
      ((y : smoothVectors (ρ.comp e.symm.toMonoidHom)) : V) ∈ W ∧ y ≠ 0) ∧
    ∀ (h : HeckeAlgebra.Corner ν L hL)
      (y : fixedVectors (smoothPart (ρ.comp e.symm.toMonoidHom)) L.toSubgroup),
      ((y : smoothVectors (ρ.comp e.symm.toMonoidHom)) : V) ∈ W →
        cornerAction ν (smoothPart (ρ.comp e.symm.toMonoidHom))
            (isSmooth_smoothPart (ρ.comp e.symm.toMonoidHom)) L hL h y =
          (χ.comp (HeckeAlgebra.Corner.pullback e μ ν K hK L hL he hKL)) h • y := by
  refine ⟨?_, fun h y hy => ?_⟩
  · obtain ⟨x, hxW, hx0⟩ := hex
    obtain ⟨y, hy⟩ := exists_fixedVector_comp_symm e K L hKL ρ x
    refine ⟨y, hy ▸ hxW, fun h0 => hx0 ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rw [← hy, h0]
    rfl
  · obtain ⟨x, hx⟩ := exists_fixedVector_of_comp_symm e K L hKL ρ y
    have h1 := cornerAction_smoothPart_comp_symm e μ ν he K hK L hL hKL ρ h y x hx
    rw [hact _ x (hx ▸ hy)] at h1
    apply Subtype.ext
    apply Subtype.ext
    rw [h1]
    change χ _ • ((x : smoothVectors ρ) : V) = χ _ • _
    rw [hx]
    rfl

end Langlands.Hecke
