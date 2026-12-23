import Langlands.Endoscopy.Weighted.RootsOfUnityTwist
import Langlands.GroupScheme.Dynamic.UnipotentFixedConjugate

/-!
# A conjugate of associated cocharacter data fixed by the roots of unity

Let `a` be an action of `μ_m` on an affine group `G` over a field `k`, `L` a separably closed
extension of `k` of characteristic `p` with `m ≠ 0` in `L`, and `X` an element of a grade of the
action. For `ξ ∈ μ_m(L)` write `θ_ξ = rootTwist a ξ _` for the automorphism of `G_L` by which `ξ`
acts. This file proves that if `φ` satisfies `IsAssociatedCocharacterData k L G X φ`, then some
conjugate `Int(w) ∘ φ` of `φ` by a rational point `w` of `U(φ)` is fixed by every `θ_ξ`.

The automorphisms `θ_ξ` are multiplicative in `ξ` (`rootTwist_mul_hom`), so the group
`rootsOfUnity m L`, of order `m` prime to `p`, acts on `G_L` through them. Each `θ_ξ` scales
`X_L`, so the third property of `IsAssociatedCocharacterData` makes `θ_ξ ∘ φ` a conjugate of `φ`
by a rational point of `P(φ)`, hence by one of `U(φ)`. The tame fixed-point theorem
`Dynamic.exists_mem_unipotent_comp_innerIso_hom_fixed_of_coprime` then gives `w`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

attribute [local instance] baseChange_isAffineHom

section Twist

variable {k : Type u} [Field k] {m : ℕ} [NeZero m] {L : Type u} [Field L] [Algebra k L]

omit [NeZero m] in
/-- The generator value of a product of points of the base change of `μ_m` is the product of
the generator values. -/
theorem baseChangeRootUnit_mul {T : Over (Spec (CommRingCat.of L))}
    (h h' : T ⟶ ((GroupScheme.baseChange (algebraBaseMap k L)).obj
      (FiniteOrderAction.rootsGroup k m)).X) :
    baseChangeRootUnit k L (h * h') = baseChangeRootUnit k L h * baseChangeRootUnit k L h' := by
  unfold baseChangeRootUnit FiniteOrderAction.pointUnit
  rw [map_mul, map_mul, MonoidHom.mul_apply, Units.val_mul]
  rfl

/-- The point `i ↦ (ξ ξ') ^ i` is the product of the points `i ↦ ξ ^ i` and `i ↦ ξ' ^ i`. -/
theorem rootPointAt_mul (T : Over (Spec (CommRingCat.of L))) {ξ ξ' : L} (hξ : ξ ^ m = 1)
    (hξ' : ξ' ^ m = 1) :
    rootPointAt k T (ξ * ξ') (by rw [mul_pow, hξ, hξ', one_mul]) =
      rootPointAt k T ξ hξ * rootPointAt k T ξ' hξ' := by
  apply baseChangeRoot_ext
  rw [baseChangeRootUnit_mul, baseChangeRootUnit_rootPointAt, baseChangeRootUnit_rootPointAt,
    baseChangeRootUnit_rootPointAt]
  exact map_mul (algebraMap (CommRingCat.of L) (FiniteOrderAction.sections T)) ξ ξ'

variable {G : GroupScheme (Spec (CommRingCat.of k))}

/-- `θ_(ξ ξ') = θ_ξ ∘ θ_ξ'`. -/
theorem rootTwist_mul_hom (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G)
    {ξ ξ' : L} (hξ : ξ ^ m = 1) (hξ' : ξ' ^ m = 1) :
    (rootTwist a (ξ * ξ') (by rw [mul_pow, hξ, hξ', one_mul])).hom =
      (rootTwist a ξ' hξ').hom ≫ (rootTwist a ξ hξ).hom := by
  refine hom_ext_points fun T x => ?_
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_rootTwist_hom, comp_rootTwist_hom,
    comp_rootTwist_hom, rootPointAt_mul T hξ hξ']
  exact (a.baseChange (algebraBaseMap k L)).mul_left _ _ _

omit [NeZero m] in
/-- An `m`-th root of unity of `L`, as an element of `L`, is an `m`-th root of unity. -/
theorem val_rootsOfUnity_pow (c : rootsOfUnity m L) : ((c : Lˣ) : L) ^ m = 1 := by
  rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity m (c : Lˣ)).mp c.2, Units.val_one]

/-- The automorphism `θ_c` of `G_L` attached to an element `c` of `rootsOfUnity m L`. -/
def rootsOfUnityTwist (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G)
    (c : rootsOfUnity m L) :
    (GroupScheme.baseChange (algebraBaseMap k L)).obj G ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj G :=
  (rootTwist a ((c : Lˣ) : L) (val_rootsOfUnity_pow c)).hom

/-- The automorphisms `θ_c` form an action of `rootsOfUnity m L`. -/
theorem rootsOfUnityTwist_mul (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G)
    (c d : rootsOfUnity m L) :
    rootsOfUnityTwist a (c * d) = rootsOfUnityTwist a d ≫ rootsOfUnityTwist a c := by
  unfold rootsOfUnityTwist
  rw [← rootTwist_mul_hom]
  rfl

end Twist

section Fixed

variable {k : Type u} [Field k] {m : ℕ} [NeZero m] {L : Type u} [Field L] [Algebra k L]
  {G : GroupScheme (Spec (CommRingCat.of k))}

/-- **A conjugate of associated cocharacter data fixed by `μ_m(L)`.** Let `L` be a separably
closed field of characteristic `p` over `k` with `m ≠ 0` in `L`, `a` an action of `μ_m` on an
affine group `G` locally of finite type over `k`, `X` an element of a grade of `a`, and `φ` a
cocharacter of `G_L` with `IsAssociatedCocharacterData k L G X φ`. Then there is a rational
point `w` of `U(φ)` such that `Int(w) ∘ φ` is fixed by `θ_ξ` for every `m`-th root of unity
`ξ ∈ L`. -/
theorem exists_mem_unipotent_comp_rootTwist_fixed [IsSepClosed L]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (p : ℕ) [Fact p.Prime] [CharP L p] (hm : (m : L) ≠ 0)
    (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G) {r : ZMod m}
    {X : Additive (lieKernel G k)} (hX : X ∈ grade a r)
    (φ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj G)
    (hφ : IsAssociatedCocharacterData k L G X φ) :
    ∃ w ∈ (Dynamic.unipotent φ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of L)))),
      ∀ (ξ : L) (hξ : ξ ^ m = 1),
        (φ ≫ (((GroupScheme.baseChange (algebraBaseMap k L)).obj G).innerIso w).hom) ≫
            (rootTwist a ξ hξ).hom =
          φ ≫ (((GroupScheme.baseChange (algebraBaseMap k L)).obj G).innerIso w).hom := by
  classical
  have : LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap k L)).obj G).X.hom := by
    change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap k L))
    infer_instance
  have : NeZero (m : L) := ⟨hm⟩
  have : Fintype (rootsOfUnity m L) := Fintype.ofFinite _
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L m
  have hcop : (Fintype.card (rootsOfUnity m L)).Coprime p := by
    rw [← Nat.card_eq_fintype_card, hζ.card_rootsOfUnity]
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 fun hpm => hm ?_)
    exact (CharP.cast_eq_zero_iff L p m).2 hpm
  have hconj : ∀ c : rootsOfUnity m L,
      ∃ u ∈ (Dynamic.unipotent φ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of L)))),
        φ ≫ rootsOfUnityTwist a c =
          φ ≫ (((GroupScheme.baseChange (algebraBaseMap k L)).obj G).innerIso u).hom := by
    intro c
    obtain ⟨g, hg, hgφ⟩ := hφ.2.2.1 (rootTwist a ((c : Lˣ) : L) (val_rootsOfUnity_pow c))
      ⟨Units.mk0 (((c : Lˣ) : L) ^ r.val) (pow_ne_zero _ (Units.ne_zero _)),
        targetMapLinear_rootTwist_of_mem_grade a _ (val_rootsOfUnity_pow c) hX⟩
    obtain ⟨u, hu, hgu⟩ := Dynamic.exists_mem_unipotent_comp_innerIso_hom_eq φ hg
    exact ⟨u, hu, hgφ.trans hgu⟩
  choose u₀ hu₀ hφu using hconj
  obtain ⟨w, hw, hfix⟩ := Dynamic.exists_mem_unipotent_comp_innerIso_hom_fixed_of_coprime p hcop
    (rootsOfUnityTwist a) (rootsOfUnityTwist_mul a) φ u₀ hu₀ hφu
  exact ⟨w, hw, fun ξ hξ => hfix (rootsOfUnity.mkOfPowEq ξ hξ)⟩

/-- **A conjugate of associated cocharacter data in the connected fixed group.** Under the
hypotheses of `exists_mem_unipotent_comp_rootTwist_fixed`, with `m ≠ 0` in `k`, let `j : C ⟶ G`
represent the fixed subgroup of the action. Then for some rational point `w` of `U(φ)` the
conjugate `Int(w) ∘ φ` factors through the base change of the identity component `C⁰`. -/
theorem exists_identityComponent_comp_eq_innerIso [IsSepClosed L]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (p : ℕ) [Fact p.Prime] [CharP L p] (hm : (m : k) ≠ 0)
    (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G)
    {C : GroupScheme (Spec (CommRingCat.of k))} [Smooth C.X.hom] [IsAffineHom C.X.hom]
    {j : C ⟶ G} (hj : a.fixedSubgroup.IsRepresentedBy j) {r : ZMod m}
    {X : Additive (lieKernel G k)} (hX : X ∈ grade a r)
    (φ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj G)
    (hφ : IsAssociatedCocharacterData k L G X φ) :
    ∃ w ∈ (Dynamic.unipotent φ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of L)))),
      ∃ ψ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶
          (GroupScheme.baseChange (algebraBaseMap k L)).obj (identityComponent C),
        ψ ≫ (GroupScheme.baseChange (algebraBaseMap k L)).map (identityComponentι C ≫ j) =
          φ ≫ (((GroupScheme.baseChange (algebraBaseMap k L)).obj G).innerIso w).hom := by
  have hmL : (m : L) ≠ 0 := by
    rw [← map_natCast (algebraMap k L) m]
    exact (map_ne_zero_iff _ (algebraMap k L).injective).mpr hm
  obtain ⟨w, hw, hfix⟩ := exists_mem_unipotent_comp_rootTwist_fixed p hmL a hX φ hφ
  obtain ⟨ψ, hψ⟩ := exists_comp_eq_of_comp_rootTwist_of_isSepClosed a hj hm _ hfix
  exact ⟨w, hw, ψ, hψ⟩

end Fixed

end Langlands.Endoscopy.Weighted.GradedNilpotent
