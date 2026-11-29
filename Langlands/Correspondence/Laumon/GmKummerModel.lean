import Langlands.Correspondence.Laumon.TameCovers
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.Connected

/-!
# The Kummer covers of the punctured line are punctured lines

A morphism from a `k`-scheme `X` to `𝔾_m = Spec k[x, x⁻¹]` is the same as a unit of `Γ(X, 𝒪)`:
`gmHomOfUnit` lifts the point of `𝔸¹` with coordinate `v` through the open immersion `𝔾_m → 𝔸¹`,
and two morphisms to `𝔾_m` over `k` pulling back the coordinate to the same function agree
(`gmOpen_hom_ext`). This gives the power maps `gmPowMap k n : y ↦ y ^ n` and the point `x = 1`
(`gmOnePoint`).

With this universal property, the Kummer cover `u ^ n = x` of `𝔾_m` is identified with `𝔾_m`
mapping to itself by `y ↦ y ^ n` (`gmKummerIso`, `gmKummerIso_hom_comp_π`): the point `y` of
`𝔾_m` goes to the point `(y ^ n, u = y)` of the cover. Hence the Kummer covers are connected
(`isConnected_gmKummerCover`), over every field and for every `n ≥ 1` prime to the
characteristic, and for `a * d = n` the power map `y ↦ y ^ a` is a morphism of Kummer covers
`{u ^ n = x} → {w ^ d = x}`, `w = u ^ a` (`gmKummerCoverHom`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

section UniversalProperty

variable {k} {X : Scheme.{u}}

/-- The point of `𝔸¹` with a unit coordinate lies in `𝔾_m`. -/
theorem range_homOfVector_subset_gmOpen (f : X ⟶ Spec (.of k)) {v : Γ(X, ⊤)} (hv : IsUnit v) :
    Set.range (AffineSpace.homOfVector f fun _ : PUnit.{u + 1} ↦ v) ⊆
      Set.range (gmOpen k).ι := by
  rintro _ ⟨y, rfl⟩
  rw [Scheme.Opens.range_ι, SetLike.mem_coe]
  have h : (AffineSpace.homOfVector f fun _ : PUnit.{u + 1} ↦ v) ⁻¹ᵁ gmOpen k = ⊤ := by
    rw [gmOpen, Scheme.preimage_basicOpen_top, lineCoordinate, AffineSpace.homOfVector_appTop_coord]
    exact Scheme.basicOpen_of_isUnit _ hv
  have hy : y ∈ (⊤ : X.Opens) := trivial
  rw [← h] at hy
  exact hy

/-- The morphism `X → 𝔾_m` of a `k`-scheme `X` pulling the coordinate back to the unit `v`. -/
def gmHomOfUnit (f : X ⟶ Spec (.of k)) {v : Γ(X, ⊤)} (hv : IsUnit v) : X ⟶ gmOpen k :=
  IsOpenImmersion.lift (gmOpen k).ι (AffineSpace.homOfVector f fun _ : PUnit.{u + 1} ↦ v)
    (range_homOfVector_subset_gmOpen f hv)

@[reassoc (attr := simp)]
theorem gmHomOfUnit_ι (f : X ⟶ Spec (.of k)) {v : Γ(X, ⊤)} (hv : IsUnit v) :
    gmHomOfUnit f hv ≫ (gmOpen k).ι = AffineSpace.homOfVector f fun _ : PUnit.{u + 1} ↦ v :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
theorem gmHomOfUnit_gmStructure (f : X ⟶ Spec (.of k)) {v : Γ(X, ⊤)} (hv : IsUnit v) :
    gmHomOfUnit f hv ≫ gmStructure k = f := by
  rw [gmStructure, gmHomOfUnit_ι_assoc, AffineSpace.homOfVector_over]

/-- Pulling back a function along `g ≫ (gmOpen k).ι`. -/
theorem appTop_gmCoordinate (g : X ⟶ gmOpen k) :
    g.appTop (gmCoordinate k) = (g ≫ (gmOpen k).ι).appTop (lineCoordinate k) := by
  rw [gmCoordinate, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

@[simp]
theorem gmHomOfUnit_appTop_gmCoordinate (f : X ⟶ Spec (.of k)) {v : Γ(X, ⊤)} (hv : IsUnit v) :
    (gmHomOfUnit f hv).appTop (gmCoordinate k) = v := by
  rw [appTop_gmCoordinate, gmHomOfUnit_ι, lineCoordinate, AffineSpace.homOfVector_appTop_coord]

/-- Two morphisms to `𝔾_m` over `k` agree if they pull back the coordinate to the same
function. -/
theorem gmOpen_hom_ext {g₁ g₂ : X ⟶ gmOpen k} (h₁ : g₁ ≫ gmStructure k = g₂ ≫ gmStructure k)
    (h₂ : g₁.appTop (gmCoordinate k) = g₂.appTop (gmCoordinate k)) : g₁ = g₂ := by
  rw [← cancel_mono (gmOpen k).ι]
  refine AffineSpace.hom_ext ?_ fun _ ↦ ?_
  · simpa [gmStructure] using h₁
  · rw [appTop_gmCoordinate, appTop_gmCoordinate] at h₂
    exact h₂

end UniversalProperty

/-- The power map `x ↦ x ^ n` of `𝔾_m`. -/
def gmPowMap (n : ℕ) : (gmOpen k : Scheme.{u}) ⟶ gmOpen k :=
  gmHomOfUnit (gmStructure k) ((gmCoordinate_isUnit k).pow n)

@[reassoc (attr := simp)]
theorem gmPowMap_gmStructure (n : ℕ) : gmPowMap k n ≫ gmStructure k = gmStructure k :=
  gmHomOfUnit_gmStructure _ _

@[simp]
theorem gmPowMap_appTop_gmCoordinate (n : ℕ) :
    (gmPowMap k n).appTop (gmCoordinate k) = gmCoordinate k ^ n :=
  gmHomOfUnit_appTop_gmCoordinate _ _

/-- `(y ^ a) ^ b = y ^ (a * b)`. -/
theorem gmPowMap_comp (a b : ℕ) : gmPowMap k a ≫ gmPowMap k b = gmPowMap k (a * b) := by
  apply gmOpen_hom_ext
  · simp
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, gmPowMap_appTop_gmCoordinate, map_pow,
      gmPowMap_appTop_gmCoordinate, gmPowMap_appTop_gmCoordinate, ← pow_mul]

/-- The point `x = 1` of `𝔾_m`. -/
def gmOnePoint : Spec (.of k) ⟶ gmOpen k :=
  gmHomOfUnit (𝟙 _) isUnit_one

instance gmOpen_connectedSpace : ConnectedSpace (gmOpen k : Scheme.{u}) :=
  inferInstance

section KummerCover

variable {Y : Scheme.{u}} (n : ℕ) (f : Γ(Y, ⊤))

/-- The second projection of the Kummer cover, to `Spec Γ(Y)[T] / (T ^ n - f)`. -/
abbrev kummerCoverSnd : Y.kummerCover n f ⟶ Spec (.of (Y.KummerAlgebra n f)) :=
  pullback.snd _ _

/-- Pulling back functions of `Y` to the Kummer cover factors through the Kummer algebra. -/
theorem kummerCoverπ_appTop :
    (Y.kummerCoverπ n f).appTop =
      Scheme.kummerStructureMap n f ≫ (Scheme.ΓSpecIso _).inv ≫ (kummerCoverSnd n f).appTop := by
  have h := congrArg Scheme.Hom.appTop (pullback.condition (f := Y.toSpecΓ)
    (g := Spec.map (Scheme.kummerStructureMap n f)))
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop] at h
  rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc, ← h,
    Iso.inv_hom_id_assoc]

theorem kummerCoverπ_appTop_apply (r : Γ(Y, ⊤)) :
    (Y.kummerCoverπ n f).appTop r =
      (kummerCoverSnd n f).appTop ((Scheme.ΓSpecIso _).inv (AdjoinRoot.of _ r)) := by
  rw [kummerCoverπ_appTop]
  rfl

/-- The root `T` of `T ^ n = f`, as a function on the Kummer cover. -/
def kummerCoverRoot : Γ(Y.kummerCover n f, ⊤) :=
  (kummerCoverSnd n f).appTop ((Scheme.ΓSpecIso _).inv (AdjoinRoot.root (X ^ n - C f)))

/-- The root `T` satisfies `T ^ n = f`. -/
theorem kummerCoverRoot_pow :
    kummerCoverRoot n f ^ n = (Y.kummerCoverπ n f).appTop f := by
  rw [kummerCoverπ_appTop_apply, kummerCoverRoot, ← map_pow, ← map_pow]
  congr 2
  have hr := AdjoinRoot.eval₂_root (X ^ n - C f : Γ(Y, ⊤)[X])
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at hr
  exact hr

theorem isUnit_kummerCoverRoot [NeZero n] (hf : IsUnit f) : IsUnit (kummerCoverRoot n f) := by
  rw [← isUnit_pow_iff (NeZero.ne n), kummerCoverRoot_pow]
  exact hf.map _

/-- A morphism `g : Z → Y'` into the Kummer cover whose second component is `Spec φ` pulls the
root `T` back to `φ T`. -/
theorem appTop_kummerCoverRoot {Z : Scheme.{u}} (g : Z ⟶ Y.kummerCover n f)
    (φ : CommRingCat.of (Y.KummerAlgebra n f) ⟶ Γ(Z, ⊤))
    (hg : g ≫ kummerCoverSnd n f = Z.toSpecΓ ≫ Spec.map φ) :
    g.appTop (kummerCoverRoot n f) = φ (AdjoinRoot.root (X ^ n - C f)) := by
  have h := congrArg Scheme.Hom.appTop hg
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop] at h
  have h2 : (Scheme.ΓSpecIso _).inv ≫ (kummerCoverSnd n f).appTop ≫ g.appTop = φ := by
    rw [h, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  rw [kummerCoverRoot, ← h2]
  rfl

/-- Two morphisms into the Kummer cover agree if they agree after the projection to `Y` and
pull back the root `T` to the same function. -/
theorem kummerCover_hom_ext {Z : Scheme.{u}} {g₁ g₂ : Z ⟶ Y.kummerCover n f}
    (h₁ : g₁ ≫ Y.kummerCoverπ n f = g₂ ≫ Y.kummerCoverπ n f)
    (h₂ : g₁.appTop (kummerCoverRoot n f) = g₂.appTop (kummerCoverRoot n f)) : g₁ = g₂ := by
  apply pullback.hom_ext h₁
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso _).inv]
  ext1
  apply AdjoinRoot.ringHom_ext
  · ext r
    have := congrArg (fun g ↦ g.appTop r) h₁
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, kummerCoverπ_appTop_apply] at this
    exact this
  · exact h₂

end KummerCover

section Kummer

variable (n : ℕ)

/-- The ring map `Γ(𝔾_m)[T] / (T ^ n - x) → Γ(𝔾_m)` sending `T` to `x` and a function `r` to its
pullback along `x ↦ x ^ n`. -/
def gmKummerRingHom :
    Scheme.KummerAlgebra (gmOpen k : Scheme.{u}) n (gmCoordinate k) →+* Γ(gmOpen k, ⊤) :=
  AdjoinRoot.lift (gmPowMap k n).appTop.hom (gmCoordinate k) (by
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, gmPowMap_appTop_gmCoordinate, sub_self])

theorem gmKummerRingHom_root :
    gmKummerRingHom k n (AdjoinRoot.root _) = gmCoordinate k := by
  rw [gmKummerRingHom, AdjoinRoot.lift_root]

/-- On the functions of `𝔾_m`, `gmKummerRingHom` is the pullback along `x ↦ x ^ n`. -/
theorem gmKummerRingHom_comp :
    Scheme.kummerStructureMap n (gmCoordinate k) ≫ CommRingCat.ofHom (gmKummerRingHom k n) =
      (gmPowMap k n).appTop := by
  ext r
  change gmKummerRingHom k n (AdjoinRoot.of _ r) = _
  exact AdjoinRoot.lift_of _

/-- The map `𝔾_m → {u ^ n = x}`, `y ↦ (y ^ n, u = y)`. -/
def gmToKummer : (gmOpen k : Scheme.{u}) ⟶
    Scheme.kummerCover (gmOpen k : Scheme.{u}) n (gmCoordinate k) :=
  pullback.lift (gmPowMap k n)
    ((gmOpen k : Scheme.{u}).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (gmKummerRingHom k n))) (by
      rw [Scheme.toSpecΓ_naturality, Category.assoc, ← gmKummerRingHom_comp, Spec.map_comp]
      rfl)

@[reassoc (attr := simp)]
theorem gmToKummer_π :
    gmToKummer k n ≫ Scheme.kummerCoverπ (gmOpen k : Scheme.{u}) n (gmCoordinate k) =
      gmPowMap k n :=
  pullback.lift_fst _ _ _

/-- `gmToKummer` pulls the root `u` back to the coordinate `y`. -/
theorem gmToKummer_appTop_kummerCoverRoot :
    (gmToKummer k n).appTop (kummerCoverRoot n (gmCoordinate k)) = gmCoordinate k := by
  rw [appTop_kummerCoverRoot n _ (gmToKummer k n) _ (pullback.lift_snd _ _ _)]
  exact gmKummerRingHom_root k n

/-- The map `{u ^ n = x} → 𝔾_m`, `(x, u) ↦ u`. -/
def kummerToGm [NeZero n] :
    Scheme.kummerCover (gmOpen k : Scheme.{u}) n (gmCoordinate k) ⟶ gmOpen k :=
  gmHomOfUnit (Scheme.kummerCoverπ _ n _ ≫ gmStructure k)
    (isUnit_kummerCoverRoot n _ (gmCoordinate_isUnit k))

theorem kummerToGm_gmPowMap [NeZero n] :
    kummerToGm k n ≫ gmPowMap k n = Scheme.kummerCoverπ _ n _ := by
  apply gmOpen_hom_ext
  · simp [kummerToGm]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, gmPowMap_appTop_gmCoordinate, map_pow,
      kummerToGm, gmHomOfUnit_appTop_gmCoordinate, kummerCoverRoot_pow]

theorem gmToKummer_kummerToGm [NeZero n] : gmToKummer k n ≫ kummerToGm k n = 𝟙 _ := by
  apply gmOpen_hom_ext
  · simp [kummerToGm]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, kummerToGm,
      gmHomOfUnit_appTop_gmCoordinate, gmToKummer_appTop_kummerCoverRoot, Scheme.Hom.id_appTop,
      CommRingCat.id_apply]

theorem kummerToGm_gmToKummer [NeZero n] : kummerToGm k n ≫ gmToKummer k n = 𝟙 _ := by
  apply kummerCover_hom_ext
  · rw [Category.assoc, gmToKummer_π, kummerToGm_gmPowMap, Category.id_comp]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, gmToKummer_appTop_kummerCoverRoot,
      kummerToGm, gmHomOfUnit_appTop_gmCoordinate, Scheme.Hom.id_appTop, CommRingCat.id_apply]

/-- **The Kummer cover is a punctured line**: `𝔾_m ≅ {u ^ n = x}`, `y ↦ (y ^ n, y)`. -/
def gmKummerIso [NeZero n] : (gmOpen k : Scheme.{u}) ≅
    Scheme.kummerCover (gmOpen k : Scheme.{u}) n (gmCoordinate k) where
  hom := gmToKummer k n
  inv := kummerToGm k n
  hom_inv_id := gmToKummer_kummerToGm k n
  inv_hom_id := kummerToGm_gmToKummer k n

/-- Under `gmKummerIso`, the projection of the Kummer cover is the power map `x ↦ x ^ n`. -/
@[reassoc (attr := simp)]
theorem gmKummerIso_hom_comp_π [NeZero n] :
    (gmKummerIso k n).hom ≫ Scheme.kummerCoverπ (gmOpen k : Scheme.{u}) n (gmCoordinate k) =
      gmPowMap k n :=
  gmToKummer_π k n

theorem gmKummerCover_obj_left [NeZero n] (hn : ¬ ringChar k ∣ n) :
    (gmKummerCover k n hn).obj.left =
      Scheme.kummerCover (gmOpen k : Scheme.{u}) n (gmCoordinate k) :=
  rfl

/-- The Kummer cover `u ^ n = x` is connected, being the image of the connected `𝔾_m` under
`gmToKummer`. -/
theorem connectedSpace_kummerCover [NeZero n] :
    ConnectedSpace (Scheme.kummerCover (gmOpen k : Scheme.{u}) n (gmCoordinate k)) := by
  refine Function.Surjective.connectedSpace (f := gmToKummer k n) (fun z ↦ ⟨kummerToGm k n z, ?_⟩)
    (gmToKummer k n).continuous
  have h := congrArg (fun g ↦ g z) (kummerToGm_gmToKummer k n)
  rw [Scheme.Hom.comp_apply] at h
  exact h

instance connectedSpace_gmKummerCover [NeZero n] (hn : ¬ ringChar k ∣ n) :
    ConnectedSpace (gmKummerCover k n hn).obj.left :=
  connectedSpace_kummerCover k n

/-- For `a * d = n`, the map of Kummer covers `{u ^ n = x} → {w ^ d = x}`, `w = u ^ a`: under
`gmKummerIso` it is the power map `y ↦ y ^ a` of `𝔾_m`. -/
def kummerPowDvdMap [NeZero n] {d : ℕ} [NeZero d] (a : ℕ) :
    Scheme.kummerCover (gmOpen k : Scheme.{u}) n (gmCoordinate k) ⟶
      Scheme.kummerCover (gmOpen k : Scheme.{u}) d (gmCoordinate k) :=
  (gmKummerIso k n).inv ≫ gmPowMap k a ≫ (gmKummerIso k d).hom

/-- For `a * d = n`, `kummerPowDvdMap` is a map over `𝔾_m`, as `(y ^ a) ^ d = y ^ n`. -/
theorem kummerPowDvdMap_π [NeZero n] {d : ℕ} [NeZero d] (a : ℕ) (h : a * d = n) :
    kummerPowDvdMap k n (d := d) a ≫
        Scheme.kummerCoverπ (gmOpen k : Scheme.{u}) d (gmCoordinate k) =
      Scheme.kummerCoverπ (gmOpen k : Scheme.{u}) n (gmCoordinate k) := by
  rw [kummerPowDvdMap, Category.assoc, Category.assoc, gmKummerIso_hom_comp_π, gmPowMap_comp, h]
  exact kummerToGm_gmPowMap k n

/-- For `a * d = n`, the morphism of Kummer covers `{u ^ n = x} → {w ^ d = x}`, `w = u ^ a`, of
finite étale covers of `𝔾_m`. -/
def gmKummerCoverHom {n d : ℕ} [NeZero n] [NeZero d] (hn : ¬ ringChar k ∣ n)
    (hd : ¬ ringChar k ∣ d) (a : ℕ) (h : a * d = n) :
    gmKummerCover k n hn ⟶ gmKummerCover k d hd :=
  ObjectProperty.homMk (MorphismProperty.Over.homMk (kummerPowDvdMap k n a)
    (kummerPowDvdMap_π k n a h))

/-- **The Kummer covers are connected**: for every `n ≥ 1` prime to the characteristic, the Kummer
cover `u ^ n = x` of `𝔾_m` is a connected object of the Galois category of finite étale covers
of `𝔾_m`. -/
theorem isConnected_gmKummerCover [NeZero n] (hn : ¬ ringChar k ∣ n) :
    PreGaloisCategory.IsConnected (gmKummerCover k n hn) :=
  Scheme.FiniteEtale.isConnected_of_connectedSpace _

end Kummer

end Langlands.Henniart.Laumon
