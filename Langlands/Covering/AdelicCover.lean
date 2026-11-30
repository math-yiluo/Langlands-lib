import Langlands.GroupTheory.ExtensionCentralPushoutKernel
import Langlands.GroupTheory.ExtensionRestrictedProduct

/-! # The restricted product of central extensions modulo a product relation

For a family of central extensions `1 → A i → E i → G i → 1`, subgroups `L i ≤ E i` almost all
of which meet `A i` trivially, and homomorphisms `m i : A i → C` to a commutative group, the
central pushout of the restricted product of the `E i` along the product of the `m i` is a
central extension of the restricted product of the `G i` by `C`, the adelic cover. If a group
extension `1 → K₀ → E₀ → G₀ → 1` maps compatibly to all `E i` and the images of every element of
`K₀` have product one, the diagonal homomorphism from `E₀` to the adelic cover factors through
`G₀`. No topology, field or Hilbert symbol occurs: the local extensions, the subgroups, the maps
and the product formula are data and hypotheses. -/

noncomputable section

namespace Langlands.Covering

open Filter Langlands.GroupTheory
open scoped RestrictedProduct

variable {ι : Type*} {A E G : ι → Type*} [∀ i, Group (A i)] [∀ i, Group (E i)]
  [∀ i, Group (G i)] (S : ∀ i, GroupExtension (A i) (E i) (G i)) (L : ∀ i, Subgroup (E i))
  (hS : ∀ i, (S i).inl.range ≤ Subgroup.center (E i))
  {C : Type*} [CommGroup C] (m : ∀ i, A i →* C)
  (hL : ∀ᶠ i in cofinite, (L i).comap (S i).inl = ⊥)

/-- The product map of the restricted kernel, with values in the centre of the commutative
group `C`. -/
def adelicProduct : RestrictedKernel S L →* Subgroup.center C :=
  (restrictedKernelProd S L m hL).codRestrict _ fun _ =>
    Subgroup.mem_center_iff.mpr fun c => mul_comm c _

@[simp] theorem coe_adelicProduct (a : RestrictedKernel S L) :
    (adelicProduct S L m hL a : C) = ∏ᶠ i, m i (a i) :=
  rfl

/-- **The adelic cover**: the restricted product of the groups `E i` relative to the subgroups
`L i`, pushed out along the product map of the kernels. -/
abbrev AdelicCover : Type _ :=
  CentralPushout (restrictedProductExtension S L) (restrictedProductExtension_central S L hS)
    (adelicProduct S L m hL)

/-- The adelic cover as an extension of the restricted product of the bases by `C`. -/
def adelicCoverExtension :
    GroupExtension C (AdelicCover S L hS m hL) (RestrictedBase S L) :=
  centralPushoutExtension (restrictedProductExtension S L)
    (restrictedProductExtension_central S L hS) (adelicProduct S L m hL)

/-- The adelic cover is a central extension. -/
theorem adelicCoverExtension_central :
    (adelicCoverExtension S L hS m hL).inl.range ≤
      Subgroup.center (AdelicCover S L hS m hL) :=
  centralPushoutExtension_central _ _ _ mul_comm

/-- The homomorphism from the restricted product of the groups `E i` to the adelic cover. -/
def adelicCoverOfRestricted : Πʳ i, [E i, L i] →* AdelicCover S L hS m hL :=
  centralPushoutFromOld (restrictedProductExtension S L)
    (restrictedProductExtension_central S L hS) (adelicProduct S L m hL)

@[simp] theorem adelicCoverExtension_rightHom_ofRestricted (e : Πʳ i, [E i, L i]) (i : ι) :
    (adelicCoverExtension S L hS m hL).rightHom (adelicCoverOfRestricted S L hS m hL e) i =
      (S i).rightHom (e i) :=
  rfl

/-- On the restricted kernel the map to the adelic cover is the product map. -/
theorem adelicCoverOfRestricted_inl (a : RestrictedKernel S L) :
    adelicCoverOfRestricted S L hS m hL (restrictedInl S L a) =
      (adelicCoverExtension S L hS m hL).inl (∏ᶠ i, m i (a i)) :=
  (DFunLike.congr_fun (centralPushout_agree (restrictedProductExtension S L)
    (restrictedProductExtension_central S L hS) (adelicProduct S L m hL)) a).symm

/-- **The product relation.** The kernel of the map from the restricted product to the adelic
cover consists of the central families with product one. -/
theorem ker_adelicCoverOfRestricted :
    (adelicCoverOfRestricted S L hS m hL).ker =
      (restrictedKernelProd S L m hL).ker.map (restrictedInl S L) := by
  rw [adelicCoverOfRestricted, ker_centralPushoutFromOld]
  congr 1
  ext a
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- If one of the maps `m i` is surjective, the adelic cover is a quotient of the restricted
product. -/
theorem adelicCoverOfRestricted_surjective {i : ι} (hm : Function.Surjective (m i)) :
    Function.Surjective (adelicCoverOfRestricted S L hS m hL) := by
  classical
  refine centralPushoutFromOld_surjective _ _ _ fun c => ?_
  obtain ⟨a, rfl⟩ := hm c
  exact ⟨RestrictedProduct.mulSingle (fun i => (L i).comap (S i).inl) i a,
    restrictedKernelProd_mulSingle S L m hL i a⟩

/-- The homomorphism from one of the groups `E i` to the adelic cover. -/
def adelicCoverOfLocal [DecidableEq ι] (i : ι) : E i →* AdelicCover S L hS m hL :=
  (adelicCoverOfRestricted S L hS m hL).comp (RestrictedProduct.mulSingleMonoidHom L i)

/-- On the kernel `A i` the map from `E i` to the adelic cover is `m i`. -/
theorem adelicCoverOfLocal_inl [DecidableEq ι] (i : ι) (a : A i) :
    adelicCoverOfLocal S L hS m hL i ((S i).inl a) =
      (adelicCoverExtension S L hS m hL).inl (m i a) := by
  have h1 : RestrictedProduct.mulSingleMonoidHom L i ((S i).inl a) =
      restrictedInl S L (RestrictedProduct.mulSingle (fun i => (L i).comap (S i).inl) i a) := by
    apply RestrictedProduct.ext
    intro k
    by_cases hk : k = i
    · subst hk
      change RestrictedProduct.mulSingle L k ((S k).inl a) k = (S k).inl
        (RestrictedProduct.mulSingle (fun i => (L i).comap (S i).inl) k a k)
      rw [RestrictedProduct.mulSingle_eq_same, RestrictedProduct.mulSingle_eq_same]
    · change RestrictedProduct.mulSingle L i ((S i).inl a) k = (S k).inl
        (RestrictedProduct.mulSingle (fun i => (L i).comap (S i).inl) i a k)
      rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hk, RestrictedProduct.mulSingle_eq_of_ne _ _ hk,
        map_one]
  change adelicCoverOfRestricted S L hS m hL
    (RestrictedProduct.mulSingleMonoidHom L i ((S i).inl a)) = _
  rw [h1, adelicCoverOfRestricted_inl]
  exact congrArg _ (restrictedKernelProd_mulSingle S L m hL i a)

/-- The image of `e : E i` in the adelic cover lies over the family supported at `i` with value
the image of `e` in `G i`. -/
theorem adelicCoverExtension_rightHom_ofLocal [DecidableEq ι] (i : ι) (e : E i) :
    (adelicCoverExtension S L hS m hL).rightHom (adelicCoverOfLocal S L hS m hL i e) =
      RestrictedProduct.mulSingle (fun i => (L i).map (S i).rightHom) i ((S i).rightHom e) := by
  refine RestrictedProduct.ext _ _ fun k => ?_
  by_cases hk : k = i
  · subst hk
    rw [RestrictedProduct.mulSingle_eq_same]
    change (S k).rightHom (RestrictedProduct.mulSingle L k e k) = _
    rw [RestrictedProduct.mulSingle_eq_same]
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hk]
    change (S k).rightHom (RestrictedProduct.mulSingle L i e k) = _
    rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hk, map_one]

/-- The kernel of the map from `E i` to the adelic cover is the image of the kernel of `m i`. -/
theorem ker_adelicCoverOfLocal [DecidableEq ι] (i : ι) :
    (adelicCoverOfLocal S L hS m hL i).ker = (m i).ker.map (S i).inl := by
  ext e
  rw [Subgroup.mem_map]
  constructor
  · intro he
    have he' : RestrictedProduct.mulSingle L i e ∈ (adelicCoverOfRestricted S L hS m hL).ker := he
    rw [ker_adelicCoverOfRestricted] at he'
    obtain ⟨a, ha, hae⟩ := he'
    have hcomp : ∀ k, (S k).inl (a k) = RestrictedProduct.mulSingle L i e k := fun k =>
      congrArg (fun x : Πʳ i, [E i, L i] => x k) hae
    have hne : ∀ k, k ≠ i → a k = 1 := fun k hk => (S k).inl_injective (by
      rw [hcomp k, RestrictedProduct.mulSingle_eq_of_ne _ _ hk, map_one])
    refine ⟨a i, ?_, ?_⟩
    · have h1 : ∏ᶠ k, m k (a k) = 1 := MonoidHom.mem_ker.mp ha
      rw [finprod_eq_single _ i fun k hk => by rw [hne k hk, map_one]] at h1
      exact MonoidHom.mem_ker.mpr h1
    · rw [hcomp i, RestrictedProduct.mulSingle_eq_same]
  · rintro ⟨a, ha, rfl⟩
    rw [MonoidHom.mem_ker, adelicCoverOfLocal_inl, MonoidHom.mem_ker.mp ha, map_one]

/-- If `m i` is injective, the group `E i` embeds in the adelic cover. -/
theorem adelicCoverOfLocal_injective [DecidableEq ι] (i : ι) (hm : Function.Injective (m i)) :
    Function.Injective (adelicCoverOfLocal S L hS m hL i) := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_adelicCoverOfLocal, (MonoidHom.ker_eq_bot_iff _).mpr hm,
    Subgroup.map_bot]

/-- The images of the groups at two distinct indices commute in the adelic cover. -/
theorem adelicCoverOfLocal_commute [DecidableEq ι] {i j : ι} (hij : i ≠ j) (e : E i)
    (e' : E j) :
    Commute (adelicCoverOfLocal S L hS m hL i e) (adelicCoverOfLocal S L hS m hL j e') := by
  have h1 : RestrictedProduct.mulSingle L i e * RestrictedProduct.mulSingle L j e' =
      RestrictedProduct.mulSingle L j e' * RestrictedProduct.mulSingle L i e :=
    RestrictedProduct.ext _ _ fun k => by
      change RestrictedProduct.mulSingle L i e k * RestrictedProduct.mulSingle L j e' k =
        RestrictedProduct.mulSingle L j e' k * RestrictedProduct.mulSingle L i e k
      by_cases hk : k = i
      · have hkj : k ≠ j := fun h => hij (hk.symm.trans h)
        rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hkj, mul_one, one_mul]
      · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hk, mul_one, one_mul]
  exact Commute.map (show Commute (RestrictedProduct.mulSingle L i e)
    (RestrictedProduct.mulSingle L j e') from h1) (adelicCoverOfRestricted S L hS m hL)

section Rational

variable {K₀ E₀ G₀ : Type*} [Group K₀] [Group E₀] [Group G₀] (S₀ : GroupExtension K₀ E₀ G₀)
  (φ : ∀ i, E₀ →* E i) (hφ : ∀ e, ∀ᶠ i in cofinite, φ i e ∈ L i)
  (h : ∀ i, K₀ →* A i) (hφh : ∀ i x, φ i (S₀.inl x) = (S i).inl (h i x))

/-- The diagonal homomorphism from a group mapping to all `E i` to the adelic cover. -/
def adelicCoverDiagonal : E₀ →* AdelicCover S L hS m hL :=
  (adelicCoverOfRestricted S L hS m hL).comp (restrictedDiagonal L φ hφ)

include hφh in
/-- The diagonal homomorphism sends `x ∈ K₀` to the image of the product of the `m i (h i x)`. -/
theorem adelicCoverDiagonal_inl (x : K₀) :
    adelicCoverDiagonal S L hS m hL φ hφ (S₀.inl x) =
      (adelicCoverExtension S L hS m hL).inl (∏ᶠ i, m i (h i x)) := by
  have hx : ∀ᶠ i in cofinite, h i x ∈ (L i).comap (S i).inl := by
    filter_upwards [hφ (S₀.inl x)] with i hi
    change (S i).inl (h i x) ∈ L i
    rw [← hφh i x]
    exact hi
  have h1 : restrictedDiagonal L φ hφ (S₀.inl x) =
      restrictedInl S L (RestrictedProduct.mk (fun i => h i x) hx) :=
    RestrictedProduct.ext _ _ fun i => hφh i x
  change adelicCoverOfRestricted S L hS m hL (restrictedDiagonal L φ hφ (S₀.inl x)) = _
  rw [h1, adelicCoverOfRestricted_inl]
  rfl

variable (hprod : ∀ x : K₀, ∏ᶠ i, m i (h i x) = 1)

include hφh hprod in
/-- Under the product formula, the diagonal homomorphism is trivial on the kernel of
`E₀ → G₀`. -/
theorem ker_rightHom_le_ker_adelicCoverDiagonal :
    S₀.rightHom.ker ≤ (adelicCoverDiagonal S L hS m hL φ hφ).ker := by
  rw [← S₀.range_inl_eq_ker_rightHom]
  rintro _ ⟨x, rfl⟩
  rw [MonoidHom.mem_ker, adelicCoverDiagonal_inl S L hS m hL S₀ φ hφ h hφh x, hprod x, map_one]

/-- **The rational lift to the adelic cover.** If the elements `m i (h i x)` have product one for
every `x` in the kernel `K₀`, the diagonal homomorphism factors through the quotient `G₀`. -/
def adelicCoverRationalLift : G₀ →* AdelicCover S L hS m hL :=
  S₀.rightHom.liftOfSurjective S₀.rightHom_surjective
    ⟨adelicCoverDiagonal S L hS m hL φ hφ,
      ker_rightHom_le_ker_adelicCoverDiagonal S L hS m hL S₀ φ hφ h hφh hprod⟩

@[simp] theorem adelicCoverRationalLift_rightHom (e : E₀) :
    adelicCoverRationalLift S L hS m hL S₀ φ hφ h hφh hprod (S₀.rightHom e) =
      adelicCoverDiagonal S L hS m hL φ hφ e :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ e

/-- The rational lift composed with the projection `E₀ → G₀` is the diagonal homomorphism. -/
theorem adelicCoverRationalLift_comp_rightHom :
    (adelicCoverRationalLift S L hS m hL S₀ φ hφ h hφh hprod).comp S₀.rightHom =
      adelicCoverDiagonal S L hS m hL φ hφ :=
  MonoidHom.ext (adelicCoverRationalLift_rightHom S L hS m hL S₀ φ hφ h hφh hprod)

/-- The rational lift is the unique homomorphism through which the diagonal factors. -/
theorem adelicCoverRationalLift_unique (σ : G₀ →* AdelicCover S L hS m hL)
    (hσ : ∀ e, σ (S₀.rightHom e) = adelicCoverDiagonal S L hS m hL φ hφ e) :
    σ = adelicCoverRationalLift S L hS m hL S₀ φ hφ h hφh hprod := by
  ext g
  obtain ⟨e, rfl⟩ := S₀.rightHom_surjective g
  rw [hσ, adelicCoverRationalLift_rightHom]

/-- **The rational lift covers the diagonal of the bases**: for homomorphisms `ψ i : G₀ → G i`
compatible with the `φ i`, the `i`-th component of the projection of the lift of `g` is
`ψ i g`. -/
theorem adelicCoverExtension_rightHom_rationalLift (ψ : ∀ i, G₀ →* G i)
    (hψ : ∀ i e, (S i).rightHom (φ i e) = ψ i (S₀.rightHom e)) (g : G₀) (i : ι) :
    (adelicCoverExtension S L hS m hL).rightHom
      (adelicCoverRationalLift S L hS m hL S₀ φ hφ h hφh hprod g) i = ψ i g := by
  obtain ⟨e, rfl⟩ := S₀.rightHom_surjective g
  rw [adelicCoverRationalLift_rightHom]
  exact hψ i e

/-- **The rational lift lies over the diagonal of `G₀`**: composed with the projection of the
adelic cover to the restricted base, it is the diagonal homomorphism `g ↦ (ψ i g)_i` of
homomorphisms `ψ i : G₀ → G i` covered by the `φ i`. -/
theorem adelicCoverExtension_rightHom_comp_rationalLift (ψ : ∀ i, G₀ →* G i)
    (hψ : ∀ i e, (S i).rightHom (φ i e) = ψ i (S₀.rightHom e)) :
    (adelicCoverExtension S L hS m hL).rightHom.comp
        (adelicCoverRationalLift S L hS m hL S₀ φ hφ h hφh hprod) =
      restrictedDiagonal (fun i => (L i).map (S i).rightHom) ψ
        (eventually_mem_map_rightHom S S₀.rightHom S₀.rightHom_surjective hφ ψ hψ) :=
  MonoidHom.ext fun g => RestrictedProduct.ext _ _ fun i =>
    adelicCoverExtension_rightHom_rationalLift S L hS m hL S₀ φ hφ h hφh hprod ψ hψ g i

/-- The rational lift is injective when the homomorphisms `ψ i : G₀ → G i` covered by the
`φ i` are jointly injective, that is, when `1` is the only element of `G₀` that every `ψ i` sends
to `1`. -/
theorem adelicCoverRationalLift_injective (ψ : ∀ i, G₀ →* G i)
    (hψ : ∀ i e, (S i).rightHom (φ i e) = ψ i (S₀.rightHom e))
    (hinj : ∀ g : G₀, (∀ i, ψ i g = 1) → g = 1) :
    Function.Injective (adelicCoverRationalLift S L hS m hL S₀ φ hφ h hφh hprod) := by
  refine (injective_iff_map_eq_one _).mpr fun g hg => hinj g fun i => ?_
  rw [← adelicCoverExtension_rightHom_rationalLift S L hS m hL S₀ φ hφ h hφh hprod ψ hψ g i, hg,
    map_one]
  rfl

end Rational

end Langlands.Covering
