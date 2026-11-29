import Langlands.MathlibBase
import Langlands.Sheaf.LisseMonodromyTransport

/-!
# Isomorphisms and short exact sequences of lisse sheaves detected on a stalk

Let `M` be a monodromy of lisse `ℓ`-adic sheaves on `Y` which is an equivalence at a geometric
point `t`. Lisse sheaves with compatibly identified stalks at `t` are isomorphic, and, on a
locally Noetherian `Y`, morphisms of lisse sheaves whose stalks at `t` form a short exact sequence
of vector spaces form a short exact sequence of `ℓ`-adic sheaves.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.ProEtale.LisseMonodromy.IsEquivalenceAt

variable {l : ℕ} [Fact l.Prime] {Y : Scheme.{u}} {Ω : Type u} [Field Ω]
  {M : LisseMonodromy l Y Ω} {t : Spec (.of (AlgebraicClosure Ω)) ⟶ Y}

/-- Two lisse sheaves whose stalks at `t` are identified compatibly with the monodromy are
isomorphic, if the monodromy at `t` is an equivalence. -/
theorem nonempty_iso_of_stalkEquiv (hM : M.IsEquivalenceAt t) {G H : LisseSheaf l Y}
    (θ : StalkSpace t G ≃ₗ[PadicAlgCl l] StalkSpace t H)
    (hθ : ∀ g v, θ (M.rep t G g v) = M.rep t H g (θ v)) : Nonempty (G ≅ H) := by
  obtain ⟨f, hf⟩ := hM.full θ.toLinearMap hθ
  have := hM.isIso_of_bijective f (by rw [hf]; exact θ.bijective)
  exact ⟨asIso f⟩

/-- A morphism of lisse sheaves on a locally Noetherian scheme whose stalk at a base point at which
the monodromy is an equivalence is surjective is an epimorphism of sheaves: its cokernel is lisse,
and the projection to it has zero stalk. -/
theorem epi_of_surjective (hM : M.IsEquivalenceAt t) [IsLocallyNoetherian Y]
    {G H : LisseSheaf l Y} (f : G ⟶ H) (hf : Function.Surjective (lisseStalkMap t f)) :
    Epi f.hom := by
  let Q : LisseSheaf l Y :=
    ⟨cokernel f.hom, (IsAdicLisseSheaf.kernel_cokernel G.property H.property f.hom).2⟩
  let π : H ⟶ Q := ObjectProperty.homMk (cokernel.π f.hom)
  have hπ : f ≫ π = ObjectProperty.homMk 0 :=
    ObjectProperty.hom_ext _ (cokernel.condition f.hom)
  have h : π = ObjectProperty.homMk 0 := hM.ext_of_lisseStalkMap <| by
    ext v
    obtain ⟨w, rfl⟩ := hf v
    have := LinearMap.congr_fun (congrArg (lisseStalkMap t) hπ) w
    rw [lisseStalkMap_comp, lisseStalkMap_zero] at this
    rw [lisseStalkMap_zero, LinearMap.zero_apply]
    simpa using this
  exact Preadditive.epi_of_cokernel_zero (congrArg (·.hom) h)

/-- **Short exact sequences on a stalk.** On a locally Noetherian scheme, morphisms `a : A ⟶ B` and
`b : B ⟶ C` of lisse sheaves whose stalks at a base point at which the monodromy is an equivalence
form a short exact sequence of vector spaces form a short exact sequence of sheaves. -/
theorem shortExact_of_lisseStalkMap (hM : M.IsEquivalenceAt t) [IsLocallyNoetherian Y]
    {A B C : LisseSheaf l Y} (a : A ⟶ B) (b : B ⟶ C)
    (ha : Function.Injective (lisseStalkMap t a)) (hb : Function.Surjective (lisseStalkMap t b))
    (hab : ∀ x, lisseStalkMap t b (lisseStalkMap t a x) = 0)
    (hexact : ∀ y, lisseStalkMap t b y = 0 → ∃ x, lisseStalkMap t a x = y) :
    ∃ h : a.hom ≫ b.hom = 0, (ShortComplex.mk _ _ h).ShortExact := by
  have h0 : a ≫ b = ObjectProperty.homMk 0 := hM.ext_of_lisseStalkMap <| by
    ext x
    rw [lisseStalkMap_comp, lisseStalkMap_zero, LinearMap.comp_apply, LinearMap.zero_apply]
    exact hab x
  have h : a.hom ≫ b.hom = 0 := congrArg (·.hom) h0
  have := hM.mono_of_injective a ha
  have := hM.epi_of_surjective b hb
  refine ⟨h, ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance⟩
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  let K : LisseSheaf l Y :=
    ⟨kernel b.hom, (IsAdicLisseSheaf.kernel_cokernel B.property C.property b.hom).1⟩
  let Q : LisseSheaf l Y :=
    ⟨cokernel a.hom, (IsAdicLisseSheaf.kernel_cokernel A.property B.property a.hom).2⟩
  let ι : K ⟶ B := ObjectProperty.homMk (kernel.ι b.hom)
  let π : B ⟶ Q := ObjectProperty.homMk (cokernel.π a.hom)
  have hι : ι ≫ b = ObjectProperty.homMk 0 := ObjectProperty.hom_ext _ (kernel.condition b.hom)
  have hπ : a ≫ π = ObjectProperty.homMk 0 := ObjectProperty.hom_ext _ (cokernel.condition a.hom)
  have hιπ : ι ≫ π = ObjectProperty.homMk 0 := hM.ext_of_lisseStalkMap <| by
    ext x
    have h1 := LinearMap.congr_fun (congrArg (lisseStalkMap t) hι) x
    rw [lisseStalkMap_comp, lisseStalkMap_zero] at h1
    obtain ⟨y, hy⟩ := hexact (lisseStalkMap t ι x) h1
    have h2 := LinearMap.congr_fun (congrArg (lisseStalkMap t) hπ) y
    rw [lisseStalkMap_comp, lisseStalkMap_zero] at h2
    rw [lisseStalkMap_comp, lisseStalkMap_zero, LinearMap.comp_apply, ← hy]
    exact h2
  exact congrArg (·.hom) hιπ

/-- **Short exact sequences through stalk identifications.** On a locally Noetherian scheme, let
`a : A ⟶ B` and `b : B ⟶ C` be morphisms of lisse sheaves whose stalk maps at a base point at
which the monodromy is an equivalence are identified, through linear isomorphisms of the stalks
with vector spaces `V₁`, `V₂`, `V₃`, with linear maps `f : V₁ → V₂` and `g : V₂ → V₃`. If
`0 → V₁ → V₂ → V₃ → 0` is short exact, so is the sequence of sheaves. -/
theorem shortExact_of_stalkEquiv (hM : M.IsEquivalenceAt t) [IsLocallyNoetherian Y]
    {A B C : LisseSheaf l Y} (a : A ⟶ B) (b : B ⟶ C)
    {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module (PadicAlgCl l) V₁] [AddCommGroup V₂]
    [Module (PadicAlgCl l) V₂] [AddCommGroup V₃] [Module (PadicAlgCl l) V₃]
    (θ₁ : StalkSpace t A ≃ₗ[PadicAlgCl l] V₁) (θ₂ : StalkSpace t B ≃ₗ[PadicAlgCl l] V₂)
    (θ₃ : StalkSpace t C ≃ₗ[PadicAlgCl l] V₃)
    (f : V₁ →ₗ[PadicAlgCl l] V₂) (g : V₂ →ₗ[PadicAlgCl l] V₃)
    (hfa : ∀ x, θ₂ (lisseStalkMap t a x) = f (θ₁ x))
    (hgb : ∀ y, θ₃ (lisseStalkMap t b y) = g (θ₂ y))
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) :
    ∃ h : a.hom ≫ b.hom = 0, (ShortComplex.mk _ _ h).ShortExact := by
  have hgf : ∀ y, g (f y) = 0 := fun y =>
    LinearMap.mem_ker.mp (hfg ▸ LinearMap.mem_range_self f y)
  refine hM.shortExact_of_lisseStalkMap a b ?_ ?_ ?_ ?_
  · intro x y hxy
    apply θ₁.injective
    apply hf
    rw [← hfa, ← hfa, hxy]
  · intro z
    obtain ⟨w, hw⟩ := hg (θ₃ z)
    refine ⟨θ₂.symm w, θ₃.injective ?_⟩
    rw [hgb, LinearEquiv.apply_symm_apply, hw]
  · intro x
    apply θ₃.injective
    rw [hgb, hfa, hgf, map_zero]
  · intro y hy
    have h0 : θ₂ y ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, ← hgb, hy, map_zero]
    rw [← hfg] at h0
    obtain ⟨z, hz⟩ := h0
    refine ⟨θ₁.symm z, θ₂.injective ?_⟩
    rw [hfa, LinearEquiv.apply_symm_apply, hz]

end AlgebraicGeometry.ProEtale.LisseMonodromy.IsEquivalenceAt
