import Langlands.Correspondence.Laumon.LocalTameFourierReduction
import Langlands.Correspondence.Laumon.CompletionRamificationProof
import Langlands.Correspondence.Laumon.EndConstantsGalois
import Langlands.Correspondence.Laumon.OriginCompletionComparison
import Langlands.FieldTheory.FiniteFieldLangKernel
import Langlands.Galois.Local.WildInertiaCommutators
import Langlands.LinearAlgebra.ProcyclicQuotientLine
import Langlands.Sheaf.AdicStalkExact

/-!
# A tame lisse line after extending the constants

After finite constant extension, any positive-rank tame lisse sheaf on the punctured
end trait admits a lisse line subobject and a tame lisse quotient.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Topology
open Langlands.Ramification.Local (commutator_mem_localWildInertia)

namespace Langlands.Henniart.Laumon

section Generic

/-- Let `e : Ω₁ →+* Ω₂` intertwine `τ` with `σ`, and let `σ` fix the image of a finite field
`k₀` in `Ω₂`. Then `τ` fixes the image of `k₀` under any ring homomorphism `i` to `Ω₁`: the
image of `e ∘ i` consists of solutions of `x ^ #k₀ = x`, which all lie in the image of `k₀`. -/
theorem apply_eq_self_of_finiteField {k₀ Ω₁ Ω₂ : Type*} [Field k₀] [Finite k₀] [Field Ω₁]
    [Field Ω₂] (i : k₀ →+* Ω₁) (j : k₀ →+* Ω₂) (e : Ω₁ →+* Ω₂) (τ : Ω₁ → Ω₁) (σ : Ω₂ → Ω₂)
    (hσ : ∀ a, σ (j a) = j a) (he : ∀ x, e (τ x) = σ (e x)) (y : k₀) : τ (i y) = i y := by
  obtain ⟨a, ha⟩ := (Langlands.FieldTheory.pow_card_eq_self_iff j (e (i y))).mp
    (Langlands.FieldTheory.map_pow_card (e.comp i) y)
  apply e.injective
  rw [he, ← ha, hσ]

/-- A linear equivalence intertwining `ρ ∘ φ` with `ρ'` carries a line stable under every
`ρ (φ h)` to a line stable under every `ρ' h`. -/
theorem exists_stable_line_of_linearEquiv {K G H V W : Type*} [Field K] [Monoid G] [Monoid H]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (ρ' : Representation K H W) (φ : H → G) (e : V ≃ₗ[K] W)
    (he : ∀ h v, e (ρ (φ h) v) = ρ' h (e v)) (L : Submodule K V)
    (hL : Module.finrank K L = 1) (hstab : ∀ h, L ≤ L.comap (ρ (φ h))) :
    ∃ L' : Submodule K W, Module.finrank K L' = 1 ∧ ∀ h, L' ≤ L'.comap (ρ' h) := by
  refine ⟨L.map (e : V →ₗ[K] W), (LinearEquiv.finrank_map_eq e L).trans hL, ?_⟩
  rintro h _ ⟨v, hv, rfl⟩
  exact ⟨ρ (φ h) v, hstab h hv, he h v⟩

/-- A monoid homomorphism that kills the commutator `g * h * g⁻¹ * h⁻¹` sends `g` and `h` to
commuting elements. -/
theorem commute_of_map_commutator_eq_one {G M : Type*} [Group G] [Monoid M] (ρ : G →* M)
    {g h : G} (hc : ρ (g * h * g⁻¹ * h⁻¹) = 1) : Commute (ρ g) (ρ h) := by
  have heq : g * h = g * h * g⁻¹ * h⁻¹ * (h * g) := by group
  have h1 : ρ (g * h) = ρ (h * g) := by
    rw [heq, map_mul ρ (g * h * g⁻¹ * h⁻¹), hc, one_mul]
  exact (map_mul ρ g h).symm.trans (h1.trans (map_mul ρ h g))

end Generic

section Monodromy

variable {ℓ : ℕ} [Fact ℓ.Prime] {Y : Scheme.{u}} {Ω : Type u} [Field Ω]
  {t : Spec (.of (AlgebraicClosure Ω)) ⟶ Y} {M : ProEtale.LisseMonodromy ℓ Y Ω}

/-- Let the monodromy of lisse sheaves on a locally Noetherian scheme be an equivalence at `t`.
A line in the stalk of a lisse sheaf `B` at `t` that is stable under the monodromy is the stalk of
a lisse subsheaf `A` of rank one whose cokernel `C` is lisse. Every element of the fundamental group
acting trivially on the stalk of `B` acts trivially on the stalks of `A` and `C`. -/
theorem exists_lisse_line_shortExact (hM : M.IsEquivalenceAt t) [IsLocallyNoetherian Y]
    (B : ProEtale.LisseSheaf ℓ Y)
    (L : Submodule (PadicAlgCl ℓ) (ProEtale.LisseMonodromy.StalkSpace t B))
    (hL : Module.finrank (PadicAlgCl ℓ) L = 1) (hstab : ∀ s, ∀ x ∈ L, M.rep t B s x ∈ L) :
    ∃ A C : ProEtale.LisseSheaf ℓ Y,
      Module.finrank (PadicAlgCl ℓ) (ProEtale.LisseMonodromy.StalkSpace t A) = 1 ∧
      (∀ s, (∀ v, M.rep t B s v = v) → (∀ v, M.rep t A s v = v) ∧ ∀ v, M.rep t C s v = v) ∧
      ∃ (f : A.obj ⟶ B.obj) (g : B.obj ⟶ C.obj) (hfg : f ≫ g = 0),
        (ShortComplex.mk f g hfg).ShortExact := by
  obtain ⟨A, a, hainj, haL⟩ := hM.exists_hom_range_eq ⟨L, fun s _ hx => hstab s _ hx⟩
  have : Mono a.hom := hM.mono_of_injective a hainj
  let C : ProEtale.LisseSheaf ℓ Y :=
    ⟨cokernel a.hom, (ProEtale.IsAdicLisseSheaf.kernel_cokernel A.property B.property a.hom).2⟩
  let b : B ⟶ C := ObjectProperty.homMk (cokernel.π a.hom)
  have hfg : a.hom ≫ b.hom = 0 := cokernel.condition a.hom
  have hSE : (ShortComplex.mk a.hom b.hom hfg).ShortExact :=
    { exact := ShortComplex.exact_cokernel a.hom
      mono_f := inferInstanceAs (Mono a.hom)
      epi_g := inferInstanceAs (Epi (cokernel.π a.hom)) }
  have hbsurj : Function.Surjective (ProEtale.lisseStalkMap t b) :=
    ProEtale.surjective_adicStalkMap t (cokernel.π a.hom)
  refine ⟨A, C, ?_, fun s hs => ⟨fun v => hainj ?_, fun v => ?_⟩, a.hom, b.hom, hfg, hSE⟩
  · rw [(LinearEquiv.ofInjective (ProEtale.lisseStalkMap t a) hainj).finrank_eq, haL]
    exact hL
  · exact (M.rep_naturality t a s v).trans (hs _)
  · obtain ⟨w, rfl⟩ := hbsurj v
    exact (M.rep_naturality t b s w).symm.trans
      (congrArg (ProEtale.lisseStalkMap t b) (hs w))

end Monodromy

section Field

variable (ℓ : ℕ) [Fact ℓ.Prime] {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
  [IsSepClosure K Ω]

/-- A Galois-stable line in the geometric stalk of a lisse sheaf `B` on `Spec K` is the stalk of a
lisse subsheaf of rank one with lisse cokernel. Galois elements acting trivially on the stalk of
`B` act trivially on the stalks of the subsheaf and the cokernel. -/
theorem exists_lisse_line_shortExact_field (B : ProEtale.LisseSheaf ℓ (Spec (.of K)))
    (L : Submodule (PadicAlgCl ℓ)
      (ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) B))
    (hL : Module.finrank (PadicAlgCl ℓ) L = 1)
    (hstab : ∀ σ, L ≤ L.comap (fieldMonodromy ℓ K Ω B σ)) :
    ∃ A C : ProEtale.LisseSheaf ℓ (Spec (.of K)),
      Module.finrank (PadicAlgCl ℓ)
          (ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω) A) = 1 ∧
      (∀ σ, (∀ v, fieldMonodromy ℓ K Ω B σ v = v) →
        (∀ v, fieldMonodromy ℓ K Ω A σ v = v) ∧ ∀ v, fieldMonodromy ℓ K Ω C σ v = v) ∧
      ∃ (f : A.obj ⟶ B.obj) (g : B.obj ⟶ C.obj) (hfg : f ≫ g = 0),
        (ShortComplex.mk f g hfg).ShortExact := by
  obtain ⟨A, C, hA, htr, hrest⟩ :=
    exists_lisse_line_shortExact (fieldMonodromy_isEquivalenceAt ℓ K Ω) B L hL fun s x hx => by
      obtain ⟨σ, rfl⟩ := (fieldGaloisToAut_isHomeomorph K Ω).surjective s
      exact hstab σ hx
  exact ⟨A, C, hA, fun σ hσ => htr (fieldGaloisToAut K Ω σ) hσ, hrest⟩

end Field

attribute [local instance] endConstantsAlgebra isAlgebraic_endConstants isSepClosure_endConstants
  Langlands.LocalField.Laurent.valuativeRel

local notation "G[" k "]" => Gal(endGenericClosure k/endField k)
local notation "I[" k "]" => IntermediateField.fixingSubgroup (endUnramifiedField k)
local notation "Lisse[" k "," ℓ "]" => ProEtale.LisseSheaf ℓ (puncturedEnd k FourierEnd.zero)
local notation "Stalk[" k "," V "]" =>
  ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint (endField k) (endGenericClosure k)) V

section End

variable (k : Type u) [Field k] [Fintype k]

/-- On the henselian end field, the commutator of two inertia elements is wild. -/
theorem commutator_mem_endWildInertia {g h : G[k]} (hg : g ∈ I[k]) (hh : h ∈ I[k]) :
    g * h * g⁻¹ * h⁻¹ ∈ endWildInertia k := by
  rw [← (henselianCompletionRamification k).1] at hg hh
  obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hg
  obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hh
  simpa only [map_mul, map_inv] using
    mem_endWildInertia_completionRestriction k
      (commutator_mem_localWildInertia (LaurentSeries k) (SeparableClosure (LaurentSeries k)) ha hb)

omit [Fintype k] in
/-- For a finite field `k₁` over `k` and any ring homomorphism `i` from `k₁` to the separable
closure of `endField k`, restriction from the Galois group over `endField k₁` fixes the image
of `i`. -/
theorem endConstantExtensionRes_apply_eq_self (k₁ : Type u) [Field k₁] [Finite k₁]
    [Algebra k k₁] (i : k₁ →+* endGenericClosure k) (σ : G[k₁]) (y : k₁) :
    endConstantExtensionRes k k₁ σ (i y) = i y :=
  apply_eq_self_of_finiteField i
    ((algebraMap (endField k₁) (endGenericClosure k₁)).comp
      ((endRing k₁).subtype.comp (endConstantHom k₁)))
    (endClosureMap k k₁) (endConstantExtensionRes k k₁ σ) σ (fun _ => σ.commutes _)
    (endClosureMap_endConstantExtensionRes k k₁ σ) y

omit [Fintype k] in
/-- If every element of a subfield `E` of the constants lies in the image of a finite field `k₁`
over `k`, then the restriction of the Galois group over `endField k₁` to the constants fixes
`E`. -/
theorem constantsGalois_endConstantExtensionRes_mem_fixingSubgroup (k₁ : Type u) [Field k₁]
    [Finite k₁] [Algebra k k₁] (E : IntermediateField k (endConstants k))
    (i : k₁ →+* endGenericClosure k) (hE : ∀ a ∈ E, ∃ y, i y = (a : endGenericClosure k))
    (σ : G[k₁]) : constantsGalois k (endConstantExtensionRes k k₁ σ) ∈ E.fixingSubgroup := by
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun a ha => Subtype.ext ?_
  obtain ⟨y, hy⟩ := hE a ha
  rw [constantsGalois_apply, ← hy]
  exact endConstantExtensionRes_apply_eq_self k k₁ i σ y

/-- The Frobenius of the constants is the restriction of a Galois element of the end field, whose
restriction generates a dense subgroup of the Galois group of the constants. -/
theorem exists_dense_zpowers_constantsGalois :
    ∃ F : G[k], Dense (Subgroup.zpowers (constantsGalois k F) : Set Gal(endConstants k/k)) := by
  obtain ⟨φ, hφ⟩ := exists_dense_zpowers_of_isSepClosure k (endConstants k)
  obtain ⟨F, hF⟩ := constantsGalois_surjective (k := k) φ
  rw [← hF] at hφ
  exact ⟨F, hφ⟩

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- On the stalk of a tame lisse sheaf, the elements of the inertia group, which are the Galois
elements acting trivially on the constants, act by commuting operators. -/
theorem commute_fieldMonodromy_of_tame (V : Lisse[k, ℓ]) (hV : IsTameEndLisse k ℓ V)
    {g h : G[k]} (hg : g ∈ (constantsGalois k).ker) (hh : h ∈ (constantsGalois k).ker) :
    Commute (fieldMonodromy ℓ (endField k) (endGenericClosure k) V g)
      (fieldMonodromy ℓ (endField k) (endGenericClosure k) V h) := by
  have hW : g * h * g⁻¹ * h⁻¹ ∈ endWildInertia k :=
    commutator_mem_endWildInertia k ((constantsGalois_eq_one_iff g).mp (MonoidHom.mem_ker.mp hg))
      ((constantsGalois_eq_one_iff h).mp (MonoidHom.mem_ker.mp hh))
  have hkill : fieldMonodromy ℓ (endField k) (endGenericClosure k) V (g * h * g⁻¹ * h⁻¹) = 1 :=
    LinearMap.ext (hV _ hW)
  exact commute_of_map_commutator_eq_one _ hkill

/-- The stalk of a nonzero tame lisse sheaf contains a line that is stable under every Galois
element whose restriction to the constants lies in a suitable open subgroup. -/
theorem exists_end_stable_line (V : Lisse[k, ℓ]) (hV : IsTameEndLisse k ℓ V)
    (hd : 0 < Module.finrank (PadicAlgCl ℓ) Stalk[k, V]) :
    ∃ H : Subgroup Gal(endConstants k/k), IsOpen (H : Set Gal(endConstants k/k)) ∧
      ∃ L : Submodule (PadicAlgCl ℓ) Stalk[k, V], Module.finrank (PadicAlgCl ℓ) L = 1 ∧
        ∀ g : G[k], constantsGalois k g ∈ H →
          L ≤ L.comap (fieldMonodromy ℓ (endField k) (endGenericClosure k) V g) := by
  obtain ⟨F, hF⟩ := exists_dense_zpowers_constantsGalois k
  have : T2Space Gal(endConstants k/k) := t2Space_constantsGalois k
  have hc : ∀ (f : Module.Dual (PadicAlgCl ℓ) Stalk[k, V]) (v : Stalk[k, V]),
      Continuous fun g : G[k] => f (fieldMonodromy ℓ (endField k) (endGenericClosure k) V g v) :=
    continuous_fieldMonodromy_coeff ℓ (fieldGaloisToAut_isHomeomorph _ _).continuous V
  exact exists_stable_line_of_procyclic_quotient
    (fieldMonodromy ℓ (endField k) (endGenericClosure k) V) hd hc
    (constantsGalois k) continuous_constantsGalois
    (fun g hg h hh => commute_fieldMonodromy_of_tame k ℓ V hV hg hh) F hF

omit [Fintype k] in
/-- A line in the stalk of a tame lisse sheaf `V` that is stable under the restrictions of the
Galois group over `endField k₁` gives a tame lisse line subobject of the constant extension of
`V` to `k₁` with tame lisse quotient. -/
theorem exists_line_constantExtension_of_stable (k₁ : Type u) [Field k₁] [Algebra k k₁]
    (V : Lisse[k, ℓ]) (hV : IsTameEndLisse k ℓ V)
    (L : Submodule (PadicAlgCl ℓ) Stalk[k, V]) (hL : Module.finrank (PadicAlgCl ℓ) L = 1)
    (hstab : ∀ σ : G[k₁], L ≤ L.comap
      (fieldMonodromy ℓ (endField k) (endGenericClosure k) V (endConstantExtensionRes k k₁ σ))) :
    ∃ A C : Lisse[k₁, ℓ], IsTameEndLisse k₁ ℓ A ∧ IsTameEndLisse k₁ ℓ C ∧
      endLisseRank ℓ A = 1 ∧
      ∃ (f : A.obj ⟶ (endLisseConstantExtension k k₁ ℓ V).obj)
        (g : (endLisseConstantExtension k k₁ ℓ V).obj ⟶ C.obj) (hfg : f ≫ g = 0),
        (ShortComplex.mk f g hfg).ShortExact := by
  let e := endLisseConstantExtensionEquiv (k₁ := k₁) ℓ V
  obtain ⟨L', hL', hstab'⟩ := exists_stable_line_of_linearEquiv
    (fieldMonodromy ℓ (endField k) (endGenericClosure k) V)
    (fieldMonodromy ℓ (endField k₁) (endGenericClosure k₁) (endLisseConstantExtension k k₁ ℓ V))
    (endConstantExtensionRes k k₁) e.toLinearEquiv
    (fun h v => LinearMap.congr_fun (e.isIntertwining' h) v) L hL hstab
  have hB := isTameEndLisse_constantExtension (k₁ := k₁) ℓ V hV
  obtain ⟨A, C, hrA, htr, hrest⟩ := exists_lisse_line_shortExact_field ℓ _ L' hL' hstab'
  exact ⟨A, C, fun σ hσ => (htr σ (hB σ hσ)).1, fun σ hσ => (htr σ (hB σ hσ)).2, hrA, hrest⟩

end End

/-- A tame lisse input of positive rank has a tame lisse line subobject and a tame lisse quotient
after a finite extension of constants. -/
theorem tameLisseLineAfterConstantExtension : TameLisseLineAfterConstantExtensionStatement.{u} := by
  intro k _ _ ℓ _ _ V hV hr
  obtain ⟨H, hH, L, hL, hstab⟩ := exists_end_stable_line k ℓ V hV hr
  obtain ⟨E, hfin, hle⟩ := (krullTopology_mem_nhds_one_iff k (endConstants k) (H : Set _)).mp
    (hH.mem_nhds H.one_mem)
  have : FiniteDimensional k E := hfin
  have : Finite E := Module.finite_of_finite k
  have : Fintype E := Fintype.ofFinite E
  obtain ⟨A, C, hA, hC, hrA, f, g, hfg, hSE⟩ := exists_line_constantExtension_of_stable k ℓ E V hV
    L hL fun σ => hstab _ (hle (constantsGalois_endConstantExtensionRes_mem_fixingSubgroup k E E
      ((endConstants k).subtype.comp (E.val : E →+* endConstants k))
      (fun a ha => ⟨⟨a, ha⟩, rfl⟩) σ))
  exact ⟨E, inferInstance, inferInstance, inferInstance, A, C, hA, hC, hrA, f, g, hfg, hSE⟩

end Langlands.Henniart.Laumon
