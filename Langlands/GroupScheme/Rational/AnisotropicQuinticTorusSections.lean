import Langlands.LinearAlgebra.CyclotomicFiveSection
import Langlands.GroupScheme.Torus.FiniteGaloisCharacterDescent
import Langlands.GroupScheme.Rational.AnisotropicCyclicTorusNorm
import Langlands.GroupScheme.Absolute.CocharacterAveraging
import Langlands.GroupScheme.Absolute.RegularPerturbation
import Langlands.GroupScheme.Rational.RelativeCentralDirections
import Langlands.GroupScheme.Rational.SplitTorusIsogenyCocharacterLinear
import Langlands.GroupScheme.CocharacterTransportNaturality
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport

/-! # Sections through subtori of an anisotropic torus split by a quintic extension

Let `L/F` be a Galois extension of degree `5` and `T` an affine commutative group scheme over
`F`, anisotropic over `F` and a split torus over `L`. Given closed subgroups `θ k : S k ⟶ T`
that become split tori over `L` and whose cocharacters span the cocharacters of `T_L`, this
module constructs homomorphisms `s k : T ⟶ S k` over `F` with `∑ k, s k ≫ θ k = 𝟙 T`
(`AnisotropicQuinticTorusSectionStatement`, proved by `anisotropicQuinticTorusSection`).

The proof splits the surjection `⊕ X_*(S k) → X_*(T)` on cocharacter lattices over `L`
equivariantly for the Galois action, using that the norm element `1 + σ + ⋯ + σ⁴` of a
generator `σ` acts by zero on cocharacters of anisotropic tori
(`Langlands.LinearAlgebra.exists_section_of_sum_pow_five_eq_zero`), transposes the splitting
to character lattices, and descends the resulting equivariant character maps to `F`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme

namespace AnisotropicQuinticTorusSections

variable (F L : Type u) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

local notation "C" => CommGroupScheme.baseChange (algebraBaseMap F L)

/-- A Galois extension of degree `5` has an automorphism of order `5`. -/
theorem exists_orderOf_eq_five (hL : Module.finrank F L = 5) :
    ∃ σ : L ≃ₐ[F] L, orderOf σ = 5 := by
  have hcard : Nat.card (L ≃ₐ[F] L) = 5 := (IsGalois.card_aut_eq_finrank F L).trans hL
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : IsCyclic (L ≃ₐ[F] L) := isCyclic_of_prime_card hcard
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := L ≃ₐ[F] L)
  exact ⟨σ, (orderOf_eq_card_of_forall_mem_zpowers hσ).trans hcard⟩

/-- The five powers of an automorphism of order `5` enumerate the Galois group. -/
theorem pow_bijective (hL : Module.finrank F L = 5) (σ : L ≃ₐ[F] L) (hσ : orderOf σ = 5) :
    Function.Bijective (fun j : Fin 5 => σ ^ (j : ℕ)) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Nat.card_fin, IsGalois.card_aut_eq_finrank F L, hL]⟩
  intro a b h
  apply Fin.ext
  exact pow_injOn_Iio_orderOf (x := σ) (by simp [hσ]) (by simp [hσ]) h

/-- Every automorphism of a Galois extension of degree `5` is a power of a given
automorphism of order `5`. -/
theorem exists_pow_eq (hL : Module.finrank F L = 5) (σ : L ≃ₐ[F] L) (hσ : orderOf σ = 5)
    (τ : L ≃ₐ[F] L) : ∃ j : ℕ, σ ^ j = τ := by
  obtain ⟨j, hj⟩ := (pow_bijective F L hL σ hσ).2 τ
  exact ⟨j, hj⟩

variable {F L}

/-- For a torus which is a closed subgroup of an anisotropic group, the first five powers of
the action of an automorphism of order `5` on the cocharacters after base change add up to
zero. -/
theorem sum_range_five_galoisRepresentation_eq_zero
    {H : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.X.hom]
    {t : T.toGrp ⟶ H} (hH : IsAnisotropic H) (ht : IsClosedSubgroup t)
    (hL : Module.finrank F L = 5) (σ : L ≃ₐ[F] L) (hσ : orderOf σ = 5) :
    ∑ i ∈ Finset.range 5, (cocharacterLattice.galoisRepresentation F L T σ) ^ i = 0 := by
  classical
  let : Fintype (L ≃ₐ[F] L) := Fintype.ofFinite _
  apply LinearMap.ext
  intro ν
  have hsum := hH.galoisOrbitSum_eq_zero (K := L) ht ν
  let e := Equiv.ofBijective _ (pow_bijective F L hL σ hσ)
  have he := e.sum_comp
    (fun τ : L ≃ₐ[F] L => cocharacterLattice.galoisRepresentation F L T τ ν)
  rw [CocharacterAveraging.galoisOrbitSum, CocharacterAveraging.orbitSum, ← he] at hsum
  rw [LinearMap.sum_apply, LinearMap.zero_apply, Finset.sum_range]
  simpa only [e, Equiv.ofBijective_apply, map_pow] using hsum

omit [FiniteDimensional F L] [IsGalois F L] in
/-- Postcomposition of cocharacters with a base-changed homomorphism commutes with the Galois
action. -/
theorem cocharacter_galoisRepresentation_comp
    {A T : CommGroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ T) (σ : L ≃ₐ[F] L)
    (ν : cocharacterLattice ((C).obj A)) :
    cocharacterLattice.galoisRepresentation F L T σ (ν ≫ (C).map f) =
      cocharacterLattice.galoisRepresentation F L A σ ν ≫ (C).map f := by
  apply Additive.ofMul.injective
  exact transportCocharacter_naturality (algebraBaseMap F L) (galoisBaseMap F L σ)
    (galoisBaseMap_over F L σ) (CommGroupScheme.groupHom f) (CommGroupScheme.groupHom ν)

/-- The pairing is compatible with pullback of characters and pushforward of cocharacters. -/
theorem latticePairing_comp {k : Type u} [CommRing k] [IsDomain k]
    {A T : CommGroupScheme (Spec (CommRingCat.of k))} (f : A ⟶ T)
    (χ : characterLattice T) (ν : cocharacterLattice A) :
    latticePairing A (f ≫ χ) ν = latticePairing T χ (ν ≫ f) := by
  simp only [latticePairing, LinearMap.mk₂_apply, Category.assoc]

/-- Sections of a finite family of closed subgroups `θ k : S k ⟶ T` of an anisotropic torus
`T` split by a Galois extension of degree `5`, when the subgroups become split tori over the
extension and their cocharacters span those of `T`. -/
theorem exists_sum_comp_eq_id (hL : Module.finrank F L = 5)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom T.X.hom]
    (hTa : IsAnisotropic T.toGrp) (hT : IsSplitTorus ((C).obj T).toGrp)
    {ι : Type u} [Fintype ι] (S : ι → CommGroupScheme (Spec (CommRingCat.of F)))
    (θ : ∀ k, S k ⟶ T) (hθ : ∀ k, IsClosedSubgroup (CommGroupScheme.groupHom (θ k)))
    (hS : ∀ k, IsSplitTorus ((C).obj (S k)).toGrp)
    (hspan : ⨆ k, LinearMap.range (RealTorusSpace.cocharacterMapInt ((C).map (θ k))) = ⊤) :
    ∃ s : ∀ k, T ⟶ S k, ∑ k, s k ≫ θ k = 𝟙 T := by
  classical
  obtain ⟨σ, hσ⟩ := exists_orderOf_eq_five F L hL
  let ρT := cocharacterLattice.galoisRepresentation F L T
  let ρS := fun k => cocharacterLattice.galoisRepresentation F L (S k)
  let σN : Module.End ℤ (cocharacterLattice ((C).obj T)) := ρT σ
  let σM : Module.End ℤ (∀ k, cocharacterLattice ((C).obj (S k))) :=
    LinearMap.pi (fun k => ρS k σ ∘ₗ LinearMap.proj k)
  have hpow : ∀ (j : ℕ) (m : ∀ k, cocharacterLattice ((C).obj (S k))) (k : ι),
      (σM ^ j) m k = (ρS k σ ^ j) (m k) := by
    intro j
    induction j with
    | zero => intro m k; rfl
    | succ j ih =>
      intro m k
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
      rfl
  have hN : ∑ i ∈ Finset.range 5, σN ^ i = 0 :=
    sum_range_five_galoisRepresentation_eq_zero (H := T.toGrp) (t := (Iso.refl T.toGrp).hom)
      hTa (IsClosedSubgroup.of_iso (Iso.refl _)) hL σ hσ
  have hM : ∑ i ∈ Finset.range 5, σM ^ i = 0 := by
    have hk : ∀ k, ∑ i ∈ Finset.range 5, (ρS k σ) ^ i = 0 := fun k => by
      have : IsAffineHom (S k).X.hom := (hθ k).isAffineHom
      exact sum_range_five_galoisRepresentation_eq_zero (H := T.toGrp) hTa (hθ k) hL σ hσ
    apply LinearMap.ext
    intro m
    funext k
    have h := LinearMap.congr_fun (hk k) (m k)
    rw [LinearMap.sum_apply, LinearMap.zero_apply] at h
    rw [LinearMap.sum_apply, Finset.sum_apply, LinearMap.zero_apply, Pi.zero_apply]
    simpa only [hpow] using h
  let φ : (∀ k, cocharacterLattice ((C).obj (S k))) →ₗ[ℤ] cocharacterLattice ((C).obj T) :=
    ∑ k, RealTorusSpace.cocharacterMapInt ((C).map (θ k)) ∘ₗ LinearMap.proj k
  have hφapply : ∀ m, φ m = ∑ k, m k ≫ (C).map (θ k) := by
    intro m
    simp only [φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rfl
  have hφ : φ ∘ₗ σM = σN ∘ₗ φ := by
    apply LinearMap.ext
    intro m
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hφapply, hφapply, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact (cocharacter_galoisRepresentation_comp (θ k) σ (m k)).symm
  have hs : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan]
    apply iSup_le
    intro k
    rintro _ ⟨ν, rfl⟩
    refine ⟨Pi.single k ν, ?_⟩
    rw [hφapply, Finset.sum_eq_single k]
    · simp only [Pi.single_eq_same]
      rfl
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, Limits.zero_comp]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have := hT.finite_cocharacterLattice
  have := hT.torsionFree_cocharacterLattice
  obtain ⟨ψ, hψσ, hφψ⟩ :=
    Langlands.LinearAlgebra.exists_section_of_sum_pow_five_eq_zero σM σN hM hN φ hφ hs
  have hψ : ∀ (τ : L ≃ₐ[F] L) (ν : cocharacterLattice ((C).obj T)) (k : ι),
      ψ (ρT τ ν) k = ρS k τ (ψ ν k) := by
    intro τ ν k
    obtain ⟨j, rfl⟩ := exists_pow_eq F L hL σ hσ τ
    have h := Module.End.commute_pow_left_of_commute hψσ.symm j
    have h' := congrFun (LinearMap.congr_fun h ν) k
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hpow] at h'
    rw [map_pow, map_pow]
    exact h'.symm
  let eX : characterLattice ((C).obj T) ≃ₗ[ℤ] Module.Dual ℤ (cocharacterLattice ((C).obj T)) :=
    LinearEquiv.ofBijective (latticePairing ((C).obj T)) hT.isPerfPair_latticePairing.bijective_left
  let Fk : ∀ k, characterLattice ((C).obj (S k)) →ₗ[ℤ] characterLattice ((C).obj T) := fun k =>
    eX.symm.toLinearMap ∘ₗ
      (latticePairing ((C).obj (S k))).compl₂ (LinearMap.proj k ∘ₗ ψ)
  have heX : ∀ k χ ν, latticePairing ((C).obj T) (Fk k χ) ν =
      latticePairing ((C).obj (S k)) χ (ψ ν k) := by
    intro k χ ν
    have h := eX.apply_symm_apply ((latticePairing ((C).obj (S k))).compl₂
      (LinearMap.proj k ∘ₗ ψ) χ)
    exact LinearMap.congr_fun h ν
  have hF : ∀ k (τ : L ≃ₐ[F] L) (χ : characterLattice ((C).obj (S k))),
      Fk k (characterLattice.galoisRepresentation F L (S k) τ χ) =
        characterLattice.galoisRepresentation F L T τ (Fk k χ) := by
    intro k τ χ
    apply hT.isPerfPair_latticePairing.bijective_left.injective
    apply LinearMap.ext
    intro ν
    have h1 := latticePairing_galoisRepresentation_right F L T τ⁻¹ (Fk k χ) ν
    have h2 := latticePairing_galoisRepresentation_right F L (S k) τ⁻¹ χ (ψ ν k)
    rw [inv_inv] at h1 h2
    rw [heX, ← h1, heX, ← h2, hψ]
  have hex : ∀ k, ∃ a : T ⟶ S k, ∀ χ, (C).map a ≫ χ = Fk k χ := fun k =>
    ((hS k).existsUnique_hom_of_equivariant_characterMap (Fk k).toAddMonoidHom (hF k)).exists
  choose s hsχ using hex
  refine ⟨s, ?_⟩
  obtain ⟨a, -, huniq⟩ := hT.existsUnique_hom_of_equivariant_characterMap
    (AddMonoidHom.id _) (fun τ χ => rfl)
  have hid : 𝟙 T = a := huniq _ (fun χ => by simp)
  rw [hid]
  apply huniq
  intro χ
  apply hT.isPerfPair_latticePairing.bijective_left.injective
  apply LinearMap.ext
  intro ν
  rw [Functor.map_sum, Preadditive.sum_comp, AddMonoidHom.id_apply]
  simp only [Functor.map_comp, Category.assoc, hsχ, map_sum, LinearMap.sum_apply]
  simp only [heX]
  have hν : φ (ψ ν) = ν := LinearMap.congr_fun hφψ ν
  rw [hφapply] at hν
  conv_rhs => rw [← hν]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact latticePairing_comp ((C).map (θ k)) χ (ψ ν k)

end AnisotropicQuinticTorusSections

/-- Let `L/F` be a Galois extension of degree `5` and `T` an affine commutative group scheme
over `F` which is anisotropic and becomes a split torus over `L`. Let `θ k : S k ⟶ T`,
for `k` in a finite type, be closed subgroups which become split tori over `L`, and assume
that the cocharacter lattice of `T_L` is the sum of the images of the cocharacter lattices of
the `(S k)_L`. Then there are homomorphisms `s k : T ⟶ S k` over `F` with
`∑ k, s k ≫ θ k = 𝟙 T`. -/
def AnisotropicQuinticTorusSectionStatement : Prop :=
  ∀ (F L : Type u) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L],
    Module.finrank F L = 5 →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom T.X.hom],
      IsAnisotropic T.toGrp →
      IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp →
      ∀ (ι : Type u) [Fintype ι] (S : ι → CommGroupScheme (Spec (CommRingCat.of F)))
        (θ : ∀ k, S k ⟶ T),
        (∀ k, IsClosedSubgroup (CommGroupScheme.groupHom (θ k))) →
        (∀ k, IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj (S k)).toGrp) →
        ⨆ k, LinearMap.range (RealTorusSpace.cocharacterMapInt
          ((CommGroupScheme.baseChange (algebraBaseMap F L)).map (θ k))) = ⊤ →
        ∃ s : ∀ k, T ⟶ S k, ∑ k, s k ≫ θ k = 𝟙 T

/-- Proof of `AnisotropicQuinticTorusSectionStatement`. -/
theorem anisotropicQuinticTorusSection : AnisotropicQuinticTorusSectionStatement.{u} := by
  intro F L _ _ _ _ _ hL T _ hTa hT ι _ S θ hθ hS hspan
  exact AnisotropicQuinticTorusSections.exists_sum_comp_eq_id hL T hTa hT S θ hθ hS hspan

end Langlands.GroupScheme
