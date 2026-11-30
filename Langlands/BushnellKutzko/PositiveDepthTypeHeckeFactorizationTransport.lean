import Langlands.BushnellKutzko.PositiveDepthTypeHeckeFactorizationStatement
import Langlands.BushnellKutzko.IntertwiningTransport

/-! # Transport of the factorization of intertwining double cosets from `Aut_F(F^n)` to
`GL_n(F)` -/

open ValuativeRel
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uF uρ

section Generic

variable {G G' : Type*} [Group G] [Group G']

/-- An isomorphism `ι : G ≃* G'` carries the double coset `J a J` onto `ι(J) ι(a) ι(J)`. -/
theorem mulEquiv_mem_doubleCoset_iff (ι : G ≃* G') (J : Subgroup G) (a g : G) :
    ι g ∈ ((J.map ι.toMonoidHom : Subgroup G') : Set G') * {ι a} * (J.map ι.toMonoidHom) ↔
      g ∈ (J : Set G) * {a} * J := by
  have hJ : ((J.map ι.toMonoidHom : Subgroup G') : Set G') = ι '' (J : Set G) :=
    Subgroup.coe_map _ _
  rw [hJ, show ({ι a} : Set G') = ι '' {a} from Set.image_singleton.symm, ← Set.image_mul,
    ← Set.image_mul]
  exact ι.injective.mem_set_image

/-- An isomorphism `ι : G ≃* G'` carries `J a J s J` onto `ι(J) ι(a) ι(J) ι(s) ι(J)`. -/
theorem mulEquiv_mem_tripleCoset_iff (ι : G ≃* G') (J : Subgroup G) (a s g : G) :
    ι g ∈ ((J.map ι.toMonoidHom : Subgroup G') : Set G') * {ι a} * (J.map ι.toMonoidHom) *
        {ι s} * (J.map ι.toMonoidHom) ↔
      g ∈ (J : Set G) * {a} * J * {s} * J := by
  have hJ : ((J.map ι.toMonoidHom : Subgroup G') : Set G') = ι '' (J : Set G) :=
    Subgroup.coe_map _ _
  rw [hJ, show ({ι a} : Set G') = ι '' {a} from Set.image_singleton.symm,
    show ({ι s} : Set G') = ι '' {s} from Set.image_singleton.symm, ← Set.image_mul,
    ← Set.image_mul, ← Set.image_mul, ← Set.image_mul]
  exact ι.injective.mem_set_image

/-- `p` normalizes `J` if and only if `ι p` normalizes `ι(J)`. -/
theorem map_conj_map_mulEquiv_eq_iff (ι : G ≃* G') (J : Subgroup G) (p : G) :
    (J.map ι.toMonoidHom).map (MulAut.conj (ι p)).toMonoidHom = J.map ι.toMonoidHom ↔
      J.map (MulAut.conj p).toMonoidHom = J := by
  have h : (J.map ι.toMonoidHom).map (MulAut.conj (ι p)).toMonoidHom =
      (J.map (MulAut.conj p).toMonoidHom).map ι.toMonoidHom := by
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext x
    simp [MulAut.conj_apply, map_mul, map_inv]
  rw [h]
  exact (Subgroup.map_injective ι.injective).eq_iff

/-- **Transport of a factorization of intertwining double cosets along an isomorphism.** Let
`ι : G ≃* G'`, `J ≤ G`, and let `I, C ⊆ G` and `I', C' ⊆ G'` correspond under `ι`. If `ι y`
admits, in `G'` with the subgroup `ι(J)`, a factorization `ι(J) p' s'₁ ⋯ s'_k ι(J)` with the
properties of `PositiveDepthTypeHeckeFactorizationStatement` relative to `I'` (intertwining)
and `C'` (centralizer), then `y` admits one in `G` with the subgroup `J`, relative to `I` and
`C`. -/
theorem exists_factorization_of_mulEquiv (ι : G ≃* G') (J : Subgroup G) {I C : Set G}
    {I' C' : Set G'} (hI : ∀ x, ι x ∈ I' ↔ x ∈ I) (hC : ∀ x, ι x ∈ C' ↔ x ∈ C) (y : G)
    (h : ∃ (p : G') (l : List G'),
      p ∈ C' ∧
      (J.map ι.toMonoidHom).map (MulAut.conj p).toMonoidHom = J.map ι.toMonoidHom ∧
      p ∈ I' ∧
      (∀ s ∈ l, s ∈ C' ∧ s * s = 1 ∧ s ∈ I' ∧
        ∀ g ∈ ((J.map ι.toMonoidHom : Subgroup G') : Set G') * {s} * (J.map ι.toMonoidHom) *
            {s} * (J.map ι.toMonoidHom),
          g ∈ I' → g ∈ J.map ι.toMonoidHom ∨
            g ∈ ((J.map ι.toMonoidHom : Subgroup G') : Set G') * {s} * (J.map ι.toMonoidHom)) ∧
      ι y ∈ ((J.map ι.toMonoidHom : Subgroup G') : Set G') * {p * l.prod} *
        (J.map ι.toMonoidHom) ∧
      ∀ (j : ℕ) (hj : j < l.length),
        ∀ g ∈ ((J.map ι.toMonoidHom : Subgroup G') : Set G') * {p * (l.take j).prod} *
            (J.map ι.toMonoidHom) * {l[j]} * (J.map ι.toMonoidHom),
          g ∈ I' → g ∈ ((J.map ι.toMonoidHom : Subgroup G') : Set G') *
            {p * (l.take (j + 1)).prod} * (J.map ι.toMonoidHom)) :
    ∃ (p : G) (l : List G),
      p ∈ C ∧
      J.map (MulAut.conj p).toMonoidHom = J ∧
      p ∈ I ∧
      (∀ s ∈ l, s ∈ C ∧ s * s = 1 ∧ s ∈ I ∧
        ∀ g ∈ (J : Set G) * {s} * J * {s} * J, g ∈ I → g ∈ J ∨ g ∈ (J : Set G) * {s} * J) ∧
      y ∈ (J : Set G) * {p * l.prod} * J ∧
      ∀ (j : ℕ) (hj : j < l.length),
        ∀ g ∈ (J : Set G) * {p * (l.take j).prod} * J * {l[j]} * J,
          g ∈ I → g ∈ (J : Set G) * {p * (l.take (j + 1)).prod} * J := by
  obtain ⟨p', l', hpC, hpN, hpI, hl, hy, hstep⟩ := h
  obtain ⟨p, rfl⟩ := ι.surjective p'
  obtain ⟨l, rfl⟩ : ∃ l : List G, l' = l.map ι :=
    ⟨l'.map ι.symm, by simp [List.map_map]⟩
  have hprod (a : G) (m : List G) : ι a * (m.map ι).prod = ι (a * m.prod) := by
    rw [map_mul, map_list_prod]
  have hJ (g : G) : ι g ∈ J.map ι.toMonoidHom ↔ g ∈ J :=
    Subgroup.mem_map_iff_mem (f := ι.toMonoidHom) ι.injective
  refine ⟨p, l, (hC p).1 hpC, (map_conj_map_mulEquiv_eq_iff ι J p).1 hpN, (hI p).1 hpI,
    ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨hsC, hss, hsI, hsg⟩ := hl (ι s) (List.mem_map_of_mem hs)
    refine ⟨(hC s).1 hsC, ι.injective (by rw [map_mul, map_one]; exact hss), (hI s).1 hsI, ?_⟩
    intro g hg hgI
    rcases hsg (ι g) ((mulEquiv_mem_tripleCoset_iff ι J s s g).2 hg) ((hI g).2 hgI) with h1 | h1
    · exact Or.inl ((hJ g).1 h1)
    · exact Or.inr ((mulEquiv_mem_doubleCoset_iff ι J s g).1 h1)
  · rw [hprod] at hy
    exact (mulEquiv_mem_doubleCoset_iff ι J _ y).1 hy
  · intro j hj g hg hgI
    have hj' : j < (l.map ι).length := by rwa [List.length_map]
    have h1 := hstep j hj' (ι g) (by
      rw [← List.map_take, hprod, List.getElem_map]
      exact (mulEquiv_mem_tripleCoset_iff ι J _ _ g).2 hg) ((hI g).2 hgI)
    rw [← List.map_take, hprod] at h1
    exact (mulEquiv_mem_doubleCoset_iff ι J _ g).1 h1

end Generic

/-- **Reduction of `PositiveDepthTypeHeckeFactorizationStatement` to `Aut_F(F^n)`.** If the
double coset factorization of the statement (a group-theoretic counterpart of BK93 (5.5.11),
(5.6.11)–(5.6.13)) holds for every pair `(J, ρ)` in `Aut_F(F^n)` exhibited as a simple type
by data of kind (a) and every `y ∈ B_β^×` intertwining `ρ`, then it holds in `GL_n(F)` in the
form of `PositiveDepthTypeHeckeFactorizationStatement`, by transport along
`Matrix.GeneralLinearGroup.toLin`. -/
theorem positiveDepthTypeHeckeFactorization_of_aut
    (hAut : ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (n : ℕ), 0 < n → ∀ (ψF : AddChar F ℂ)
      (S : Stratum 𝒪[F] F (Fin n → F)) (q : S.DefiningSequenceChoice) (e : ℕ)
      (J : Subgroup (Module.End F (Fin n → F))ˣ) (W : Type uρ) [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ J W), IsSimpleTypeData ψF S q e ρ →
      ∀ y ∈ centralizerUnitGroup S.b, y ∈ representationSelfIntertwining ρ →
      ∃ (p : (Module.End F (Fin n → F))ˣ) (l : List (Module.End F (Fin n → F))ˣ),
        p ∈ centralizerUnitGroup S.b ∧
        J.map (MulAut.conj p).toMonoidHom = J ∧
        p ∈ representationSelfIntertwining ρ ∧
        (∀ s ∈ l, s ∈ centralizerUnitGroup S.b ∧ s * s = 1 ∧
          s ∈ representationSelfIntertwining ρ ∧
          ∀ g ∈ (J : Set (Module.End F (Fin n → F))ˣ) * {s} * J * {s} * J,
            g ∈ representationSelfIntertwining ρ →
              g ∈ J ∨ g ∈ (J : Set (Module.End F (Fin n → F))ˣ) * {s} * J) ∧
        y ∈ (J : Set (Module.End F (Fin n → F))ˣ) * {p * l.prod} * J ∧
        ∀ (j : ℕ) (hj : j < l.length),
          ∀ g ∈ (J : Set (Module.End F (Fin n → F))ˣ) * {p * (l.take j).prod} * J * {l[j]} * J,
            g ∈ representationSelfIntertwining ρ →
              g ∈ (J : Set (Module.End F (Fin n → F))ˣ) * {p * (l.take (j + 1)).prod} * J) :
    PositiveDepthTypeHeckeFactorizationStatement.{uF, uρ} := by
  intro F _ _ _ _ n hn ψF J ρ S q e h y hyB hyI
  let ι : GeneralLinear n F ≃* (Module.End F (Fin n → F))ˣ := Matrix.GeneralLinearGroup.toLin
  have hcoe : ∀ j : J, ((glSubgroupToAutEquiv J j : glSubgroupToAut J) :
      (Module.End F (Fin n → F))ˣ) = ι (j : GeneralLinear n F) :=
    fun _ => rfl
  have hcomp : (glRepresentationToAut ρ).comp (glSubgroupToAutEquiv J).toMonoidHom =
      ρ.representation := by
    ext j : 1
    exact glRepresentationToAut_apply ρ j
  have hI (x : GeneralLinear n F) :
      ι x ∈ representationSelfIntertwining (glRepresentationToAut ρ) ↔
        x ∈ representationSelfIntertwining ρ.representation := by
    have h1 := selfIntertwines_comp_mulEquiv_iff ι.toMonoidHom ι.injective
      (glSubgroupToAutEquiv J) hcoe (glRepresentationToAut ρ) x
    rw [hcomp] at h1
    exact h1.symm
  exact exists_factorization_of_mulEquiv ι J hI (C := ι ⁻¹' (centralizerUnitGroup S.b : Set _))
    (fun _ => Iff.rfl) y
    (hAut F n hn ψF S q e (glSubgroupToAut J) (ρ : Type uρ) (glRepresentationToAut ρ) h (ι y)
      hyB ((hI y).2 hyI))

end Langlands.BushnellKutzko
