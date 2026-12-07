import Langlands.Covering.BrylinskiDeligne.SplitK2CoverExistence

/-! # Essential surjectivity of the incarnation of bisector data

Every Brylinski–Deligne lattice datum `(Q, 𝓔, φ)` is isomorphic to the incarnation of a
bisector datum `(D, η)`.

* `Langlands.GroupTheory.nonempty_equiv_of_commutator`: two central extensions of a free
  abelian group by the same group, whose commutators are given by the same function of the
  projections, are equivalent.
* `LatticeDatum.nonempty_carrierEquiv`: for every bisector `D` of `Q`, the sign-cocycle
  extension of `D` is equivalent to the extension `𝓔` of a lattice datum.
* `LatticeDatum.bisectorDatumOfEquiv`, `LatticeDatum.isoOfEquiv`: along such an equivalence `ψ`,
  the comparison `φ` sends the distinguished lift of each simple coroot `α^∨` to a point
  `ψ(α^∨, aₐ)`; with `η(α^∨) = aₐ`, the incarnation of `(D, η)` is isomorphic to the lattice
  datum by `ψ`.
* `incarnationEssSurj`: the proof of `IncarnationEssSurjStatement`.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped commutatorElement

namespace Langlands.GroupTheory

section FreeAbelian

variable {ι Y : Type*} [AddCommGroup Y] (b : Module.Basis ι ℤ Y)

/-- The homomorphism from the free group on the indices of a basis `b` of `Y`, sending each
generator to the corresponding basis vector. -/
def basisFreeGroupHom : FreeGroup ι →* Multiplicative Y :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (b i)

@[simp] theorem basisFreeGroupHom_of (i : ι) :
    basisFreeGroupHom b (FreeGroup.of i) = Multiplicative.ofAdd (b i) :=
  FreeGroup.lift_apply_of

theorem basisFreeGroupHom_surjective : Function.Surjective (basisFreeGroupHom b) := by
  intro y
  have hy : Multiplicative.toAdd y ∈ Submodule.span ℤ (Set.range b) := by
    rw [b.span_eq]
    exact Submodule.mem_top
  suffices h : ∀ z (hz : z ∈ Submodule.span ℤ (Set.range b)),
      Multiplicative.ofAdd z ∈ (basisFreeGroupHom b).range from h _ hy
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨FreeGroup.of i, basisFreeGroupHom_of b i⟩
  | zero => exact Subgroup.one_mem _
  | add x y _ _ hx hy =>
    rw [ofAdd_add]
    exact Subgroup.mul_mem _ hx hy
  | smul n x _ hx =>
    rw [ofAdd_zsmul]
    exact Subgroup.zpow_mem _ hx n

/-- The kernel of `basisFreeGroupHom` lies in the commutator subgroup: the free abelian group
on a basis is the abelianization of the free group on the same indices. -/
theorem ker_basisFreeGroupHom_le : (basisFreeGroupHom b).ker ≤ commutator (FreeGroup ι) := by
  let ρ : Multiplicative Y →* Abelianization (FreeGroup ι) :=
    AddMonoidHom.toMultiplicativeLeft
      (b.constr ℤ fun i => Additive.ofMul (Abelianization.of (FreeGroup.of i))).toAddMonoidHom
  have hρ : ρ.comp (basisFreeGroupHom b) = Abelianization.of := by
    apply FreeGroup.ext_hom
    intro i
    change Additive.toMul (b.constr ℤ (fun i => Additive.ofMul (Abelianization.of
      (FreeGroup.of i))) (Multiplicative.toAdd (basisFreeGroupHom b (FreeGroup.of i)))) = _
    rw [basisFreeGroupHom_of, toAdd_ofAdd, Module.Basis.constr_basis]
    rfl
  intro w hw
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, ← hρ, MonoidHom.comp_apply,
    (MonoidHom.mem_ker).mp hw, map_one]

variable {A H₁ H₂ : Type*} [Group A] [Group H₁] [Group H₂]

include b in

/-- Two central extensions of a free abelian group `Y` by the same group `A`, whose
commutators `⁅x, y⁆` are the images of the same function `β` of the projections of `x` and `y`,
are equivalent. The equivalence is the homomorphism that sends `inl a` to `inl a` and the
image of a word in chosen lifts of the basis vectors to the image of the same word in the
chosen lifts on the other side; it is well defined because a word mapping to zero in `Y` lies
in the commutator subgroup of the free group, where both images are given by `β`. -/
theorem nonempty_equiv_of_commutator (S₁ : GroupExtension A H₁ (Multiplicative Y))
    (S₂ : GroupExtension A H₂ (Multiplicative Y))
    (h₁ : S₁.inl.range ≤ Subgroup.center H₁) (h₂ : S₂.inl.range ≤ Subgroup.center H₂)
    (β : Multiplicative Y → Multiplicative Y → A)
    (hc₁ : ∀ x y, ⁅x, y⁆ = S₁.inl (β (S₁.rightHom x) (S₁.rightHom y)))
    (hc₂ : ∀ x y, ⁅x, y⁆ = S₂.inl (β (S₂.rightHom x) (S₂.rightHom y))) :
    Nonempty (S₁.Equiv S₂) := by
  choose g₁ hg₁ using fun i => S₁.rightHom_surjective (Multiplicative.ofAdd (b i))
  choose g₂ hg₂ using fun i => S₂.rightHom_surjective (Multiplicative.ofAdd (b i))
  have hπ₁ : S₁.rightHom.comp (FreeGroup.lift g₁) = basisFreeGroupHom b :=
    FreeGroup.ext_hom _ _ fun i => by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, hg₁, basisFreeGroupHom_of]
  have hπ₂ : S₂.rightHom.comp (FreeGroup.lift g₂) = basisFreeGroupHom b :=
    FreeGroup.ext_hom _ _ fun i => by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, hg₂, basisFreeGroupHom_of]
  -- On the commutator subgroup of the free group both lifts take matching central values.
  have hcomm : ∀ w ∈ commutator (FreeGroup ι), ∃ c : A,
      FreeGroup.lift g₁ w = S₁.inl c ∧ FreeGroup.lift g₂ w = S₂.inl c := by
    intro w hw
    rw [commutator_eq_closure] at hw
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨u, v, rfl⟩ := hx
      refine ⟨β (basisFreeGroupHom b u) (basisFreeGroupHom b v), ?_, ?_⟩
      · rw [map_commutatorElement, hc₁, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply, hπ₁]
      · rw [map_commutatorElement, hc₂, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply, hπ₂]
    | one => exact ⟨1, by rw [map_one, map_one], by rw [map_one, map_one]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨c, hc1, hc2⟩ := hx
      obtain ⟨d, hd1, hd2⟩ := hy
      exact ⟨c * d, by rw [map_mul, hc1, hd1, map_mul], by rw [map_mul, hc2, hd2, map_mul]⟩
    | inv x _ hx =>
      obtain ⟨c, hc1, hc2⟩ := hx
      exact ⟨c⁻¹, by rw [map_inv, hc1, map_inv], by rw [map_inv, hc2, map_inv]⟩
  let Θ₁ : A × FreeGroup ι →* H₁ := S₁.inl.noncommCoprod (FreeGroup.lift g₁)
    fun a x => (Subgroup.mem_center_iff.mp (h₁ ⟨a, rfl⟩) (FreeGroup.lift g₁ x)).symm
  let Θ₂ : A × FreeGroup ι →* H₂ := S₂.inl.noncommCoprod (FreeGroup.lift g₂)
    fun a x => (Subgroup.mem_center_iff.mp (h₂ ⟨a, rfl⟩) (FreeGroup.lift g₂ x)).symm
  have hΘ₁ : ∀ z, Θ₁ z = S₁.inl z.1 * FreeGroup.lift g₁ z.2 := fun _ => rfl
  have hΘ₂ : ∀ z, Θ₂ z = S₂.inl z.1 * FreeGroup.lift g₂ z.2 := fun _ => rfl
  have hsurj : Function.Surjective Θ₁ := by
    intro x
    obtain ⟨w, hw⟩ := basisFreeGroupHom_surjective b (S₁.rightHom x)
    have hmem : x * (FreeGroup.lift g₁ w)⁻¹ ∈ S₁.inl.range := by
      rw [S₁.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
        ← MonoidHom.comp_apply, hπ₁, hw, mul_inv_cancel]
    obtain ⟨a, ha⟩ := hmem
    refine ⟨(a, w), ?_⟩
    rw [hΘ₁, ha, inv_mul_cancel_right]
  have hker : Θ₁.ker ≤ Θ₂.ker := by
    rintro ⟨a, w⟩ h
    rw [MonoidHom.mem_ker, hΘ₁] at h
    rw [MonoidHom.mem_ker, hΘ₂]
    have hw : w ∈ commutator (FreeGroup ι) := by
      apply ker_basisFreeGroupHom_le b
      rw [MonoidHom.mem_ker, ← hπ₁, MonoidHom.comp_apply]
      have h' := congrArg S₁.rightHom h
      rwa [map_mul, GroupExtension.rightHom_inl, one_mul, map_one] at h'
    obtain ⟨c, hc1, hc2⟩ := hcomm w hw
    change S₁.inl a * FreeGroup.lift g₁ w = 1 at h
    rw [hc1, ← map_mul] at h
    have hac : a * c = 1 := S₁.inl_injective (h.trans (map_one _).symm)
    change S₂.inl a * FreeGroup.lift g₂ w = 1
    rw [hc2, ← map_mul, hac, map_one]
  let Φ : H₁ →* H₂ := Θ₁.liftOfSurjective hsurj ⟨Θ₂, hker⟩
  have hΦ : ∀ z, Φ (Θ₁ z) = Θ₂ z := fun z =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨Θ₂, hker⟩ z
  refine ⟨GroupExtension.Equiv.ofMonoidHom Φ (MonoidHom.ext fun a => ?_)
    (MonoidHom.ext fun x => ?_)⟩
  · have h := hΦ (a, 1)
    rw [hΘ₁, hΘ₂, map_one, mul_one, map_one, mul_one] at h
    exact h
  · obtain ⟨⟨a, w⟩, rfl⟩ := hsurj x
    rw [MonoidHom.comp_apply, hΦ, hΘ₁, hΘ₂, map_mul, map_mul, GroupExtension.rightHom_inl,
      GroupExtension.rightHom_inl, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply (S₁.rightHom),
      hπ₁, hπ₂]

end FreeAbelian

end Langlands.GroupTheory

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupTheory

variable {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {Q : WeylInvariantQuadraticForm p}

namespace LatticeDatum

variable {E : Type v} [Group E] (𝔈 : LatticeDatum p Q E)

/-- For every bisector `D` of `Q`, the sign-cocycle extension of `D` is equivalent to the
extension of `Y` by `Fˣ` of a lattice datum: both are central with commutator `(-1) ^ B_Q`. -/
theorem nonempty_carrierEquiv (D : Bisector Q.form) :
    Nonempty ((LatticeSignExtension.groupExtension F D.form).Equiv 𝔈.extension) := by
  obtain ⟨_, ⟨b⟩⟩ := exists_orderedCocharacterBasis p
  exact nonempty_equiv_of_commutator b _ _ (LatticeSignExtension.central F D.form) 𝔈.central
    (fun x y => (-1 : Fˣ) ^ polarization Q.form x.toAdd y.toAdd)
    (BisectorDatum.carrier_commutator ⟨D, 1⟩) 𝔈.commutator

variable {𝔈}

section Transport

variable (D : Bisector Q.form)
    (ψ : (LatticeSignExtension.groupExtension F D.form).Equiv 𝔈.extension)

/-- The coefficient `aₐ` of the point of the sign-cocycle extension of `D` that the equivalence
`ψ` sends to the image under the comparison of the distinguished lift of the simple coroot
`α^∨`. -/
def transportedCoefficient (i : p.base.support) : Fˣ :=
  letI := signCoefficientAction F (Y := cocharacterLattice p.torus)
  (ψ.symm (𝔈.comparison (simpleCorootLift p (corootPolarization p Q.form) i)).1.1).left

/-- The bisector datum `(D, η)` with `η(α^∨) = aₐ` on the simple coroots. -/
def bisectorDatumOfEquiv : BisectorDatum p Q where
  bisector := D
  eta := AddMonoidHom.toMultiplicativeLeft ((simpleCorootBasis p).constr ℤ fun i =>
    Additive.ofMul (transportedCoefficient D ψ i)).toAddMonoidHom

theorem bisectorDatumOfEquiv_eta (i : p.base.support) :
    (bisectorDatumOfEquiv D ψ).eta (Multiplicative.ofAdd (simpleCorootBasis p i)) =
      transportedCoefficient D ψ i := by
  change Additive.toMul ((simpleCorootBasis p).constr ℤ (fun i =>
    Additive.ofMul (transportedCoefficient D ψ i)) (simpleCorootBasis p i)) = _
  rw [Module.Basis.constr_basis]
  rfl

/-- The point of the sign-cocycle extension with simple coroot `α^∨` and coefficient `aₐ` is
sent by `ψ` to the first coordinate of the image of the distinguished lift under the
comparison. -/
theorem apply_mk_transportedCoefficient (i : p.base.support) :
    ψ (LatticeSignExtension.mk F D.form (corootLatticeInclusion p (simpleCorootBasis p i))
        (transportedCoefficient D ψ i)) =
      (𝔈.comparison (simpleCorootLift p (corootPolarization p Q.form) i)).1.1 := by
  let := signCoefficientAction F (Y := cocharacterLattice p.torus)
  let z := 𝔈.comparison (simpleCorootLift p (corootPolarization p Q.form) i)
  have hz : z.1.2 = Multiplicative.ofAdd (simpleCorootBasis p i) :=
    𝔈.comparison.rightHom_map (simpleCorootLift p (corootPolarization p Q.form) i)
  have hright : (ψ.symm z.1.1).right =
      Multiplicative.ofAdd (corootLatticeInclusion p (simpleCorootBasis p i)) := by
    change (LatticeSignExtension.groupExtension F D.form).rightHom (ψ.symm z.1.1) = _
    rw [GroupExtension.Equiv.rightHom_map]
    have hp : 𝔈.extension.rightHom z.1.1 = corootLatticeHom p z.1.2 := z.property
    change 𝔈.extension.rightHom z.1.1 = _
    rw [hp]
    rw [hz]
    rfl
  have hmk : LatticeSignExtension.mk F D.form (corootLatticeInclusion p (simpleCorootBasis p i))
      (transportedCoefficient D ψ i) = ψ.symm z.1.1 := by
    rw [← LatticeSignExtension.mk_right_left F D.form (ψ.symm z.1.1), hright]
    rfl
  rw [hmk]
  exact ψ.toMulEquiv.apply_symm_apply z.1.1

/-- The isomorphism of lattice data from the incarnation of `bisectorDatumOfEquiv D ψ` to the
given lattice datum, with underlying equivalence `ψ`. -/
def isoOfEquiv : LatticeDatum.Iso (bisectorDatumOfEquiv D ψ).incarnation 𝔈 where
  equiv := ψ
  comparison_comm x := by
    let δ := bisectorDatumOfEquiv D ψ
    let ψ' : (LatticeSignExtension.groupExtension F δ.bisector.form).Equiv 𝔈.extension := ψ
    have h : (pullbackExtensionCongr ψ' (corootLatticeHom p)).toMulEquiv.toMonoidHom.comp
          δ.comparisonHom =
        𝔈.comparison.toMulEquiv.toMonoidHom := by
      apply rigidifiedCoroot_hom_ext
      · rw [MonoidHom.comp_assoc, BisectorDatum.comparisonHom_comp_inl]
        exact MonoidHom.ext fun a =>
          ((pullbackExtensionCongr ψ' (corootLatticeHom p)).map_inl a).trans
            (𝔈.comparison.map_inl a).symm
      · intro i
        apply Subtype.ext
        change ((pullbackExtensionCongr ψ' (corootLatticeHom p)
            (δ.comparisonHom (simpleCorootLift p _ i)) : Pullback _ _) :
              E × Multiplicative (CorootLattice p)) =
          ((𝔈.comparison (simpleCorootLift p _ i) : Pullback _ _) :
            E × Multiplicative (CorootLattice p))
        rw [pullbackExtensionCongr_apply_coe, BisectorDatum.comparisonHom,
          rigidifiedCorootLift_simpleCorootLift]
        change (ψ (LatticeSignExtension.mk F D.form
            (corootLatticeInclusion p (simpleCorootBasis p i))
            (δ.eta (Multiplicative.ofAdd (simpleCorootBasis p i)))),
          Multiplicative.ofAdd (simpleCorootBasis p i)) = _
        rw [bisectorDatumOfEquiv_eta, apply_mk_transportedCoefficient]
        exact Prod.ext rfl
          (𝔈.comparison.rightHom_map (simpleCorootLift p (corootPolarization p Q.form) i)).symm
    exact DFunLike.congr_fun h x

end Transport

end LatticeDatum

/-- **Essential surjectivity of the incarnation.** Every lattice datum `(Q, 𝓔, φ)` is
isomorphic to the incarnation of a bisector datum `(D, η)`. -/
theorem incarnationEssSurj : IncarnationEssSurjStatement.{u, v} := by
  intro F _ G _ p Q E _ 𝔈
  obtain ⟨D⟩ := Q.nonempty_bisector
  obtain ⟨ψ⟩ := 𝔈.nonempty_carrierEquiv D
  exact ⟨LatticeDatum.bisectorDatumOfEquiv D ψ, ⟨LatticeDatum.isoOfEquiv D ψ⟩⟩

end Langlands.Covering.BrylinskiDeligne
