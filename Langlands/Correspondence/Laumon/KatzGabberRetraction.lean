import Langlands.Correspondence.Laumon.KatzGabberRetractionReductionStatement
import Langlands.Correspondence.Laumon.ConstantCovers
import Langlands.Correspondence.Laumon.TameCoverSurjectivity
import Langlands.CategoryTheory.Galois.EquivalenceRetraction
import Langlands.CategoryTheory.Galois.NormalSubgroupObject
import Langlands.GroupTheory.SylowPowerCriterion
import Langlands.CategoryTheory.Galois.FiberFunctorIsoProof

/-!
# The Katz–Gabber retraction theorem from the special-cover equivalence

Katz (1986), Corollaries (1.4.7)–(1.4.11), pp. 81–83, and Laumon (1987), Théorème (2.2.2.2),
p. 157. This module proves `KatzGabberRetractionReductionStatement`: Katz's equivalence for
special covers (`SpecialCoverEquivalenceStatement`) implies the retraction theorem
(`KatzGabberRetractionStatement`).

For a finite field `k` and an end `e`, write `t = gmEndPoint k e`, `G = π₁(𝔾_m, t)` (the
automorphisms of `fiber t`), `ρ = gmLocalMonodromy k e : Gal(Ω/K) → G` and `I` for the inertia
group, the automorphisms fixing `endUnramifiedField k`. If pullback to the punctured end is an
equivalence on special covers, `autRetraction` of
`Langlands.CategoryTheory.Galois.EquivalenceRetraction` gives the **special retraction**
`specialRetraction k e : G → Gal(Ω/K)`, characterised by `specialRetraction k e g = σ` exactly
when `g` and `ρ σ` agree on the fibres of all special covers. It is a continuous retraction of `ρ`
with kernel the kernel of the special quotient; constant covers are special
(`Langlands.Correspondence.Laumon.ConstantCovers`), so this kernel is geometric and the retraction
maps the geometric fundamental group into `I`
(`mem_fixingSubgroup_of_mem_gmGeometricSubgroup`).

Uniqueness rests on the **geometric uniqueness lemma** `eq_one_of_mem_coverKernel_specialCover`:
a continuous homomorphism from the geometric fundamental group into `I`, trivial on the kernel of
the tame quotient at the opposite end, is trivial on the kernel of the special quotient. For each
cover of the punctured end one builds, from an open normal subgroup of `G`, a special cover of
`𝔾_m` through which the homomorphism acts (Sylow input from `exists_inertia_exponents`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open Langlands.CategoryTheory.Galois

section Kernel

variable {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- A larger class of covers has a smaller common kernel. -/
theorem coverKernel_anti (t : Spec (.of Ω) ⟶ Y) {P Q : ObjectProperty Y.FiniteEtale}
    (h : P ≤ Q) : coverKernel t Q ≤ coverKernel t P :=
  fun _ hg E hE x => hg E (h E hE) x

end Kernel

section OpenSubgroup

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [ZeroDimensionalSpace H]

/-- For an open subgroup `A` of a subgroup `G` of a compact zero-dimensional topological group
`H` there is an open normal subgroup `W` of `H` containing the normal core of `A` in `H` whose
elements in `G` lie in `A`: `W = core(A) ⊔ V` for an open normal subgroup `V` of `H` with
`V ∩ G ⊆ A`. -/
theorem exists_open_normal_normalCore_le (G : Subgroup H) (A : Subgroup G)
    (hA : IsOpen (A : Set G)) :
    ∃ W : Subgroup H, W.Normal ∧ IsOpen (W : Set H) ∧ (A.map G.subtype).normalCore ≤ W ∧
      ∀ x : G, (x : H) ∈ W → x ∈ A := by
  obtain ⟨O, hO, hOA⟩ := isOpen_induced_iff.mp hA
  have h1O : (1 : H) ∈ O := by
    have : (1 : G) ∈ Subtype.val ⁻¹' O := by
      rw [hOA]
      exact A.one_mem
    exact this
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1O
  refine ⟨(A.map G.subtype).normalCore ⊔ V.toSubgroup, inferInstance,
    Subgroup.isOpen_mono le_sup_right V.isOpen', le_sup_left, fun x hx => ?_⟩
  obtain ⟨a, ha, v, hv, hav⟩ := Subgroup.mem_sup_of_normal_right.1 hx
  obtain ⟨a', ha', rfl⟩ := (A.map G.subtype).normalCore_le ha
  have hvG : v ∈ G := by
    have : v = (a' : H)⁻¹ * x := by
      rw [← hav]
      exact (inv_mul_cancel_left (a' : H) v).symm
    rw [this]
    exact G.mul_mem (G.inv_mem a'.2) x.2
  have hvA : (⟨v, hvG⟩ : G) ∈ A := by
    have : (⟨v, hvG⟩ : G) ∈ Subtype.val ⁻¹' O := hV hv
    rwa [hOA] at this
  have hxA : x = a' * ⟨v, hvG⟩ := Subtype.ext hav.symm
  rw [hxA]
  exact A.mul_mem ha' hvA

end OpenSubgroup

section Split

/-- A homomorphism `r'` between subgroups takes the value `σ` at `g` if it takes the value `σ` at
`a` and the value `1` at `a⁻¹ * g`. -/
theorem coe_apply_eq_of_apply_inv_mul {G Γ : Type*} [Group G] [Group Γ] {H : Subgroup G}
    {I : Subgroup Γ} (r' : H →* I) {a g : G} (ha : a ∈ H) (hg : g ∈ H) (hag : a⁻¹ * g ∈ H)
    {σ : Γ} (hσ : σ ∈ I) (h₁ : r' ⟨a, ha⟩ = ⟨σ, hσ⟩) (h₂ : r' ⟨a⁻¹ * g, hag⟩ = 1) :
    (r' ⟨g, hg⟩ : Γ) = σ := by
  have h : (⟨g, hg⟩ : H) = ⟨a, ha⟩ * ⟨a⁻¹ * g, hag⟩ := Subtype.ext (mul_inv_cancel_left a g).symm
  rw [h, map_mul, h₁, h₂, mul_one]

/-- A subgroup containing `a` and `a⁻¹ * b` contains `b`. -/
theorem mem_of_inv_mul_mem {G : Type*} [Group G] (H : Subgroup G) {a b : G} (ha : a ∈ H)
    (hab : a⁻¹ * b ∈ H) : b ∈ H := by
  have h := H.mul_mem ha hab
  rwa [mul_inv_cancel_left] at h

/-- A homomorphism taking the same value at `a` and `b` is trivial at `a⁻¹ * b`. -/
theorem apply_inv_mul_eq_one {G Γ : Type*} [Group G] [Group Γ] (r : G →* Γ) {a b : G} {σ : Γ}
    (ha : r a = σ) (hb : r b = σ) : r (a⁻¹ * b) = 1 := by
  rw [map_mul, map_inv, ha, hb, inv_mul_cancel]

/-- Every subgroup contains `a⁻¹ * a`. -/
theorem inv_mul_self_mem {G : Type*} [Group G] (H : Subgroup G) (a : G) : a⁻¹ * a ∈ H := by
  rw [inv_mul_cancel]
  exact H.one_mem

end Split

section Retraction

variable (k : Type u) [Field k] (e : FourierEnd)

local notation "Ft" => Scheme.FiniteEtale.fiber (gmEndPoint k e)
local notation "Fs" =>
  Scheme.FiniteEtale.fiber (fieldGeometricPoint (endField k) (endGenericClosure k))
local notation "Φe" => Scheme.FiniteEtale.pullback (puncturedEndToGm k e)
local notation "ce" => Scheme.FiniteEtale.pullbackFiberIso (puncturedEndToGm k e)
  (fieldGeometricPoint (endField k) (endGenericClosure k))

/-- The local monodromy map is the transport of automorphisms of the fibre functor of the
punctured end along pullback to the punctured end. -/
theorem gmLocalMonodromy_eq_autTransport (σ : Gal(endGenericClosure k/endField k)) :
    gmLocalMonodromy k e σ =
      autTransport Ft Fs Φe ce (fieldGaloisToAut (endField k) (endGenericClosure k) σ) :=
  rfl

/-- The kernel of the tame quotient at the opposite end lies in the kernel of the special
quotient. -/
theorem coverKernel_tame_le_specialCover :
    coverKernel (gmEndPoint k e) (IsTameCoverAt k e.opposite) ≤
      coverKernel (gmEndPoint k e) (specialCover k e) :=
  coverKernel_anti _ fun _ hE => hE.1

/-- The kernel of the tame quotient at the opposite end lies in the geometric fundamental
group. -/
theorem coverKernel_tame_le_gmGeometricSubgroup [Finite k] :
    coverKernel (gmEndPoint k e) (IsTameCoverAt k e.opposite) ≤
      gmGeometricSubgroup k (gmEndPoint k e) :=
  (coverKernel_tame_le_specialCover k e).trans (coverKernel_specialCover_le_gmGeometricSubgroup k e)

/-- A finite étale cover of `𝔾_m` on whose fibre the kernel of the tame quotient at the opposite
end acts trivially is tame at the opposite end: transport along an isomorphism of fibre functors
(`fiberFunctorIsoExists`) carries the local monodromy at the opposite end into automorphisms of
`fiber (gmEndPoint k e)`, those of wild inertia into this kernel. -/
theorem isTameCoverAt_opposite_of_forall (Y : (gmOpen k : Scheme.{u}).FiniteEtale)
    (hY : ∀ g ∈ coverKernel (gmEndPoint k e) (IsTameCoverAt k e.opposite),
      ∀ y : (Ft).obj Y, g • y = y) :
    IsTameCoverAt k e.opposite Y := by
  intro σ hσ y
  obtain ⟨γ⟩ := fiberFunctorIsoExists (Scheme.FiniteEtale.fiber (gmEndPoint k e.opposite)) Ft
  let c := Functor.leftUnitor (Scheme.FiniteEtale.fiber (gmEndPoint k e.opposite)) ≪≫ γ
  let τ := autTransport Ft (Scheme.FiniteEtale.fiber (gmEndPoint k e.opposite)) (𝟭 _) c
    (gmLocalMonodromy k e.opposite σ)
  have hτ : τ ∈ coverKernel (gmEndPoint k e) (IsTameCoverAt k e.opposite) :=
    fun E hE => (autTransport_smul_eq_self_iff _ _ _ _ _ E).2 (hE σ hσ)
  exact (autTransport_smul_eq_self_iff _ _ _ _ _ Y).1 (hY τ hτ) y

/-- The geometric fundamental group is normal, as a kernel. -/
instance gmGeometricSubgroup_normal {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (t : Spec (.of Ω) ⟶ gmOpen k) : (gmGeometricSubgroup k t).Normal := by
  unfold gmGeometricSubgroup
  infer_instance

/-- **The core of the geometric uniqueness lemma.** Let `A` be an open subgroup of the geometric
fundamental group containing its elements in the kernel of the tame quotient at the opposite end,
and `Q` a subgroup of the geometric fundamental group with `g ^ m ∈ Q` for every `g`, for some `m`
prime to `p`, such that all conjugates of `g ^ p ^ j` lie in `A` for `g ∈ Q`. Then the geometric
elements of the kernel of the special quotient lie in `A`.

An open normal subgroup `W` of `π₁(𝔾_m)` containing the normal core of `A` and with
`W ∩ π₁^geom ⊆ A` (`exists_open_normal_normalCore_le`) contains the tame kernel, since that kernel
is normal. The cover `Y` with stabiliser kernel exactly `W` (`exists_obj_smul_eq_self_iff_mem`) is
special: it is tame at the opposite end (`isTameCoverAt_opposite_of_forall`), and the image of `Q`
in its geometric monodromy group is a `p`-group absorbing prime-to-`p` powers, so the unique Sylow
`p`-subgroup (`subsingleton_sylow_map_of_forall_pow_mem`). So the special kernel lies in `W`. -/
theorem mem_of_mem_coverKernel_specialCover [Finite k]
    (A : Subgroup (gmGeometricSubgroup k (gmEndPoint k e)))
    (hA : IsOpen (A : Set (gmGeometricSubgroup k (gmEndPoint k e))))
    (hNA : ∀ x : gmGeometricSubgroup k (gmEndPoint k e),
      (x : Aut Ft) ∈ coverKernel (gmEndPoint k e) (IsTameCoverAt k e.opposite) → x ∈ A)
    (Q : Subgroup (gmGeometricSubgroup k (gmEndPoint k e))) {m j : ℕ}
    (hm : m.Coprime (ringChar k)) (hQm : ∀ g, g ^ m ∈ Q)
    (hQA : ∀ g ∈ Q, ∀ b : Aut Ft, b * (g : Aut Ft) ^ ringChar k ^ j * b⁻¹ ∈
      A.map (gmGeometricSubgroup k (gmEndPoint k e)).subtype)
    (x : gmGeometricSubgroup k (gmEndPoint k e))
    (hx : (x : Aut Ft) ∈ coverKernel (gmEndPoint k e) (specialCover k e)) : x ∈ A := by
  have hp : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  obtain ⟨W, hWn, hWo, hAW, hWA⟩ :=
    exists_open_normal_normalCore_le (gmGeometricSubgroup k (gmEndPoint k e)) A hA
  have hNW : coverKernel (gmEndPoint k e) (IsTameCoverAt k e.opposite) ≤ W :=
    le_trans (Subgroup.normal_le_normalCore.2 fun n hn =>
      Subgroup.mem_map.2 ⟨⟨n, coverKernel_tame_le_gmGeometricSubgroup k e hn⟩, hNA _ hn, rfl⟩) hAW
  obtain ⟨Y, hY⟩ := exists_obj_smul_eq_self_iff_mem Ft W hWo
  have hYtame : IsTameCoverAt k e.opposite Y :=
    isTameCoverAt_opposite_of_forall k e Y fun g hg => (hY g).2 (hNW hg)
  have hYsylow : Subsingleton (Sylow (ringChar k)
      (gmGeometricMonodromyGroup k (gmEndPoint k e) Y)) :=
    Langlands.GroupTheory.subsingleton_sylow_map_of_forall_pow_mem _ Q hm hQm
      fun g hg y => (hY _).2 (hAW fun b => hQA g hg b) y
  exact hWA x ((hY x).1 (hx Y ⟨hYtame, hYsylow⟩))

/-- Pullback to the punctured end trait, restricted to the full subcategory of special covers. -/
abbrev specialCoverRestriction :
    (specialCover k e).FullSubcategory ⥤ (puncturedEnd k e).FiniteEtale :=
  (specialCover k e).ι ⋙ Φe

/-- Katz's equivalence for special covers, in the form of `SpecialCoverEquivalenceStatement`,
makes pullback to the punctured end an equivalence from the full subcategory of special covers
onto the finite étale covers of the punctured end. -/
theorem specialCover_isEquivalence [Finite k] (h : SpecialCoverEquivalenceStatement.{u}) :
    (specialCoverRestriction k e).IsEquivalence := by
  obtain ⟨h1, h2⟩ := h k e
  have : ((specialCover k e).ι ⋙ Φe).Faithful :=
    ⟨fun {X Y} a b hab => InducedCategory.hom_ext ((h1 X.obj Y.obj X.property Y.property).1 hab)⟩
  have : ((specialCover k e).ι ⋙ Φe).Full :=
    ⟨fun {X Y} f => by
      obtain ⟨g, hg⟩ := (h1 X.obj Y.obj X.property Y.property).2 f
      exact ⟨ObjectProperty.homMk g, hg⟩⟩
  have : ((specialCover k e).ι ⋙ Φe).EssSurj :=
    ⟨fun D => by
      obtain ⟨E, hE, ⟨i⟩⟩ := h2 D
      exact ⟨⟨E, hE⟩, ⟨i⟩⟩⟩
  exact {}


variable [(specialCoverRestriction k e).IsEquivalence]

/-- **The special retraction** `π₁(𝔾_m, gmEndPoint k e) → Gal(Ω/K)`: the retraction of
`autRetraction` attached to the equivalence on special covers, followed by the inverse of the
isomorphism `fieldGaloisContinuousMulEquiv` from the Galois group of the end field onto the
automorphisms of the fibre functor of the punctured end. -/
def specialRetraction : Aut Ft →* Gal(endGenericClosure k/endField k) :=
  (fieldGaloisContinuousMulEquiv (endField k)
    (endGenericClosure k)).symm.toMulEquiv.toMonoidHom.comp
      (autRetraction Ft Fs Φe ce (specialCover k e))

/-- `specialRetraction k e g = σ` exactly when `g` and `gmLocalMonodromy k e σ` agree on the
fibres of all special covers. -/
theorem specialRetraction_eq_iff (g : Aut Ft) (σ : Gal(endGenericClosure k/endField k)) :
    specialRetraction k e g = σ ↔ ∀ E, specialCover k e E →
      g.asIso.hom.app E = (gmLocalMonodromy k e σ).asIso.hom.app E := by
  have h : specialRetraction k e g = σ ↔ autRetraction Ft Fs Φe ce (specialCover k e) g =
      fieldGaloisToAut (endField k) (endGenericClosure k) σ := by
    change (fieldGaloisContinuousMulEquiv (endField k) (endGenericClosure k)).symm _ = σ ↔ _
    rw [ContinuousMulEquiv.symm_apply_eq, fieldGaloisContinuousMulEquiv_apply]
  rw [h]
  exact autRetraction_eq_iff _ _ _ _ _ _ _

theorem specialRetraction_gmLocalMonodromy (σ : Gal(endGenericClosure k/endField k)) :
    specialRetraction k e (gmLocalMonodromy k e σ) = σ :=
  (specialRetraction_eq_iff k e _ σ).2 fun _ _ => rfl

theorem continuous_specialRetraction : Continuous (specialRetraction k e) :=
  (fieldGaloisContinuousMulEquiv (endField k) (endGenericClosure k)).symm.continuous.comp
    (continuous_autRetraction Ft Fs Φe ce (specialCover k e))

/-- The kernel of the special retraction is the kernel of the special quotient. -/
theorem specialRetraction_eq_one_iff (g : Aut Ft) :
    specialRetraction k e g = 1 ↔ g ∈ coverKernel (gmEndPoint k e) (specialCover k e) := by
  rw [specialRetraction_eq_iff, map_one]
  refine forall_congr' fun E => imp_congr_right fun _ => ?_
  constructor
  · intro h x
    change g.asIso.hom.app E x = x
    rw [h]
    rfl
  · intro h
    ext x
    exact h x

theorem ker_specialRetraction :
    (specialRetraction k e).ker = coverKernel (gmEndPoint k e) (specialCover k e) := by
  ext g
  exact specialRetraction_eq_one_iff k e g

/-- The special retraction maps the geometric fundamental group into the inertia group. -/
theorem specialRetraction_mem_fixingSubgroup [Finite k] {g : Aut Ft}
    (hg : g ∈ gmGeometricSubgroup k (gmEndPoint k e)) :
    specialRetraction k e g ∈ (endUnramifiedField k).fixingSubgroup := by
  generalize hσdef : specialRetraction k e g = σ
  have h1 : specialRetraction k e (g⁻¹ * gmLocalMonodromy k e σ) = 1 :=
    apply_inv_mul_eq_one (specialRetraction k e) hσdef (specialRetraction_gmLocalMonodromy k e σ)
  have hs : g⁻¹ * gmLocalMonodromy k e σ ∈ coverKernel (gmEndPoint k e) (specialCover k e) :=
    (specialRetraction_eq_one_iff k e _).1 h1
  have hρ : gmLocalMonodromy k e σ ∈ gmGeometricSubgroup k (gmEndPoint k e) :=
    mem_of_inv_mul_mem _ hg (coverKernel_specialCover_le_gmGeometricSubgroup k e hs)
  exact mem_fixingSubgroup_of_mem_gmGeometricSubgroup k e _ hρ σ (inv_mul_self_mem _ _)

/-- The special retraction is a Katz–Gabber retraction. -/
theorem isKatzGabberRetraction_specialRetraction [Finite k] :
    IsKatzGabberRetraction k e (specialRetraction k e) :=
  ⟨continuous_specialRetraction k e,
    (coverKernel_tame_le_specialCover k e).trans (ker_specialRetraction k e).ge,
    specialRetraction_gmLocalMonodromy k e,
    fun _ hg => specialRetraction_mem_fixingSubgroup k e hg⟩

/-- Injectivity of local monodromy modulo the kernel of the tame quotient at the opposite end. -/
theorem eq_one_of_gmLocalMonodromy_mem (σ : Gal(endGenericClosure k/endField k))
    (h : gmLocalMonodromy k e σ ∈ coverKernel (gmEndPoint k e) (IsTameCoverAt k e.opposite)) :
    σ = 1 := by
  rw [← specialRetraction_gmLocalMonodromy k e σ]
  exact (specialRetraction_eq_one_iff k e _).2 (coverKernel_tame_le_specialCover k e h)

/-- **Inertia exponents** of a finite étale cover `X` of the punctured end. There are a subgroup
`P` of `Gal(Ω/K)`, an integer `m` prime to `p` and `j` such that `y ^ m ∈ P` for every `y` in the
inertia group and `y ^ p ^ j` acts trivially on the fibre of `X` for every `y ∈ P`. With `E` the
special cover with `E ×_{𝔾_m} η_e ≅ X`, `P` is the preimage under local monodromy of the unique
Sylow `p`-subgroup of the geometric monodromy group of `E`, `m` its index and `p ^ j` its
order; inertia maps into the geometric fundamental group
(`gmLocalMonodromy_mem_gmGeometricSubgroup_of_mem_fixingSubgroup`). -/
theorem exists_inertia_exponents [Finite k] (X : (puncturedEnd k e).FiniteEtale) :
    ∃ (P : Subgroup Gal(endGenericClosure k/endField k)) (m j : ℕ), m.Coprime (ringChar k) ∧
      (∀ y ∈ (endUnramifiedField k).fixingSubgroup, y ^ m ∈ P) ∧
      ∀ y ∈ P, ∀ z : (Fs).obj X,
        fieldGaloisToAut (endField k) (endGenericClosure k) (y ^ ringChar k ^ j) • z = z := by
  have hp : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  let E := (specialCoverRestriction k e).objPreimage X
  let i : (specialCoverRestriction k e).obj E ≅ X :=
    (specialCoverRestriction k e).objObjPreimageIso X
  have : Subsingleton (Sylow (ringChar k) ((gmGeometricSubgroup k (gmEndPoint k e)).map
      (MulAction.toPermHom _ ((Scheme.FiniteEtale.fiber (gmEndPoint k e)).obj E.obj)))) :=
    E.property.2
  obtain ⟨P, m, j, hm, hPI, hPU⟩ :=
    Langlands.GroupTheory.exists_pow_mem_of_subsingleton_sylow_map (p := ringChar k)
      (α := (Scheme.FiniteEtale.fiber (gmEndPoint k e)).obj E.obj) (gmLocalMonodromy k e)
      (gmGeometricSubgroup k (gmEndPoint k e))
      (endUnramifiedField k).fixingSubgroup
      (fun y hy => gmLocalMonodromy_mem_gmGeometricSubgroup_of_mem_fixingSubgroup k e y hy)
  refine ⟨P, m, j, hm, hPI, fun y hy z => ?_⟩
  have h2 := hPU y hy
  rw [gmLocalMonodromy_eq_autTransport, autTransport_smul_eq_self_iff] at h2
  exact (forall_smul_eq_self_iff_of_iso Fs i _).1 h2 z

open PreGaloisCategory in
/-- The geometric uniqueness lemma on the fibre of one cover `X` of the punctured end; see
`eq_one_of_mem_coverKernel_specialCover`. -/
theorem smul_eq_of_mem_coverKernel_specialCover [Finite k]
    (φ : gmGeometricSubgroup k (gmEndPoint k e) →* Gal(endGenericClosure k/endField k))
    (hφ : Continuous φ) (hI : ∀ x, φ x ∈ (endUnramifiedField k).fixingSubgroup)
    (hN : ∀ x : gmGeometricSubgroup k (gmEndPoint k e),
      (x : Aut Ft) ∈ coverKernel (gmEndPoint k e) (IsTameCoverAt k e.opposite) → φ x = 1)
    (X : (puncturedEnd k e).FiniteEtale) (x : gmGeometricSubgroup k (gmEndPoint k e))
    (hx : (x : Aut Ft) ∈ coverKernel (gmEndPoint k e) (specialCover k e)) (z : (Fs).obj X) :
    fieldGaloisToAut (endField k) (endGenericClosure k) (φ x) • z = z := by
  let G := gmGeometricSubgroup k (gmEndPoint k e)
  let ψ := fieldGaloisToAut (endField k) (endGenericClosure k)
  have hψ : Continuous ψ := (fieldGaloisToAut_isHomeomorph _ _).continuous
  obtain ⟨P, m, j, hm, hPI, hPU⟩ := @exists_inertia_exponents k _ e ‹_› ‹_› X
  -- the subgroup `A₀` of geometric elements whose image acts trivially on the fibre of `X`
  let A₀ : Subgroup G := ((MulAction.toPermHom (Aut Fs) ((Fs).obj X)).comp (ψ.comp φ)).ker
  have hA₀ (g : G) : g ∈ A₀ ↔ ∀ z : (Fs).obj X, ψ (φ g) • z = z :=
    MonoidHom.mem_ker.trans (fixesFiber_iff_toPermHom_eq_one Fs (ψ (φ g)) X).symm
  have hA₀open : IsOpen (A₀ : Set G) := by
    have : (A₀ : Set G) = ⋂ z : (Fs).obj X, (fun g : G => ψ (φ g) • z) ⁻¹' {z} := by
      ext g
      simp only [SetLike.mem_coe, hA₀, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    rw [this]
    exact isOpen_iInter_of_finite fun z =>
      (((hψ.comp hφ).smul continuous_const).isOpen_preimage _ (isOpen_discrete {z}))
  -- the geometric elements all of whose conjugates have image in `P`
  let Q₀ : Subgroup G := ⨅ b : Aut Ft, P.comap (φ.comp (MulAut.conjNormal b).toMonoidHom)
  have hQm (g : G) : g ^ m ∈ Q₀ := Subgroup.mem_iInf.2 fun b => by
    rw [Subgroup.mem_comap, map_pow]
    exact hPI _ (hI _)
  have hQA (g : G) (hg : g ∈ Q₀) (b : Aut Ft) :
      b * (g : Aut Ft) ^ ringChar k ^ j * b⁻¹ ∈ A₀.map G.subtype := by
    have hb : φ (MulAut.conjNormal b g) ∈ P := Subgroup.mem_iInf.1 hg b
    refine ⟨(MulAut.conjNormal b g) ^ ringChar k ^ j, (hA₀ _).2 fun z => ?_, ?_⟩
    · rw [map_pow]
      exact hPU _ hb z
    · simp
  exact (hA₀ x).1 (mem_of_mem_coverKernel_specialCover k e A₀ hA₀open
    (fun n hn => (hA₀ n).2 fun z => by rw [hN n hn, map_one, one_smul]) Q₀ hm hQm hQA x hx) z

/-- **The geometric uniqueness lemma.** A continuous homomorphism `φ` from the geometric
fundamental group to `Gal(Ω/K)` with values in the inertia group and trivial on the kernel of the
tame quotient at the opposite end is trivial on the kernel of the special quotient.

It suffices that `φ x` acts trivially on the fibre of every finite étale cover `X` of the punctured
end. Let `A` be the open subgroup of geometric elements `g` with `φ g` acting trivially on the
fibre of `X`, and take inertia exponents `P, m, p ^ j` of `X` (`exists_inertia_exponents`). The
geometric elements all of whose conjugates have `φ`-image in `P` form a subgroup `Q` containing
`g ^ m` for every `g`, and the conjugates of `g ^ p ^ j` for `g ∈ Q` lie in `A`; so
`mem_of_mem_coverKernel_specialCover` applies. -/
theorem eq_one_of_mem_coverKernel_specialCover [Finite k]
    (φ : gmGeometricSubgroup k (gmEndPoint k e) →* Gal(endGenericClosure k/endField k))
    (hφ : Continuous φ) (hI : ∀ x, φ x ∈ (endUnramifiedField k).fixingSubgroup)
    (hN : ∀ x : gmGeometricSubgroup k (gmEndPoint k e),
      (x : Aut Ft) ∈ coverKernel (gmEndPoint k e) (IsTameCoverAt k e.opposite) → φ x = 1)
    (x : gmGeometricSubgroup k (gmEndPoint k e))
    (hx : (x : Aut Ft) ∈ coverKernel (gmEndPoint k e) (specialCover k e)) :
    φ x = 1 := by
  apply (fieldGaloisToAut_isHomeomorph (endField k) (endGenericClosure k)).injective
  rw [map_one]
  exact eq_one_of_forall_smul_eq_self fun X z =>
    smul_eq_of_mem_coverKernel_specialCover k e φ hφ hI hN X x hx z

/-- **Uniqueness of the Katz–Gabber retraction.** -/
theorem eq_specialRetraction_of_isKatzGabberRetraction [Finite k]
    (r : Aut Ft →* Gal(endGenericClosure k/endField k)) (hr : IsKatzGabberRetraction k e r) :
    r = specialRetraction k e := by
  obtain ⟨hc, hN, hρ, hI⟩ := hr
  refine MonoidHom.ext fun g => ?_
  set σ := specialRetraction k e g
  have hs : (gmLocalMonodromy k e σ)⁻¹ * g ∈ coverKernel (gmEndPoint k e) (specialCover k e) :=
    (specialRetraction_eq_one_iff k e _).1 (by
      rw [map_mul, map_inv, specialRetraction_gmLocalMonodromy, inv_mul_cancel])
  have hsG := coverKernel_specialCover_le_gmGeometricSubgroup k e hs
  have key : r ((gmLocalMonodromy k e σ)⁻¹ * g) = 1 :=
    eq_one_of_mem_coverKernel_specialCover k e
      (r.comp (gmGeometricSubgroup k (gmEndPoint k e)).subtype)
      (hc.comp continuous_subtype_val) (fun x => hI x x.2) (fun x hx => hN hx) ⟨_, hsG⟩ hs
  calc r g = r (gmLocalMonodromy k e σ * ((gmLocalMonodromy k e σ)⁻¹ * g)) := by
        rw [mul_inv_cancel_left]
    _ = σ := by rw [map_mul, hρ, key, mul_one]

/-- The geometric uniqueness lemma for homomorphisms with values in the inertia group. -/
theorem eq_one_of_mem_coverKernel_specialCover_inertia [Finite k]
    (r' : gmGeometricSubgroup k (gmEndPoint k e) →* (endUnramifiedField k).fixingSubgroup)
    (hr' : Continuous r')
    (hN : ∀ x : gmGeometricSubgroup k (gmEndPoint k e),
      (x : Aut Ft) ∈ coverKernel (gmEndPoint k e) (IsTameCoverAt k e.opposite) → r' x = 1)
    (x : gmGeometricSubgroup k (gmEndPoint k e))
    (hx : (x : Aut Ft) ∈ coverKernel (gmEndPoint k e) (specialCover k e)) :
    r' x = 1 :=
  Subtype.ext (eq_one_of_mem_coverKernel_specialCover k e
    ((endUnramifiedField k).fixingSubgroup.subtype.comp r')
    (continuous_subtype_val.comp hr') (fun y => (r' y).2)
    (fun y hy => by
      change ((r' y : (endUnramifiedField k).fixingSubgroup) :
        Gal(endGenericClosure k/endField k)) = 1
      rw [hN y hy]
      rfl) x hx)

/-- **The geometric uniqueness clause.** A continuous homomorphism from the geometric fundamental
group to the inertia group, trivial on the tame kernel at the opposite end and retracting local
monodromy on inertia, is the restriction of the special retraction. -/
theorem eq_specialRetraction_of_geometric [Finite k]
    (r' : gmGeometricSubgroup k (gmEndPoint k e) →* (endUnramifiedField k).fixingSubgroup)
    (hr' : Continuous r')
    (hN : ∀ g (hg : g ∈ gmGeometricSubgroup k (gmEndPoint k e)),
      g ∈ coverKernel (gmEndPoint k e) (IsTameCoverAt k e.opposite) → r' ⟨g, hg⟩ = 1)
    (hρ : ∀ σ (hσ : σ ∈ (endUnramifiedField k).fixingSubgroup)
      (h : gmLocalMonodromy k e σ ∈ gmGeometricSubgroup k (gmEndPoint k e)),
      r' ⟨gmLocalMonodromy k e σ, h⟩ = ⟨σ, hσ⟩)
    (g : Aut Ft) (hg : g ∈ gmGeometricSubgroup k (gmEndPoint k e)) :
    (r' ⟨g, hg⟩ : Gal(endGenericClosure k/endField k)) = specialRetraction k e g := by
  generalize hσdef : specialRetraction k e g = σ
  have hσ : σ ∈ (endUnramifiedField k).fixingSubgroup :=
    hσdef ▸ specialRetraction_mem_fixingSubgroup k e hg
  have hρσ : gmLocalMonodromy k e σ ∈ gmGeometricSubgroup k (gmEndPoint k e) :=
    gmLocalMonodromy_mem_gmGeometricSubgroup_of_mem_fixingSubgroup k e σ hσ
  have hs : (gmLocalMonodromy k e σ)⁻¹ * g ∈ coverKernel (gmEndPoint k e) (specialCover k e) :=
    (specialRetraction_eq_one_iff k e _).1 (MonoidHom.mem_ker.1 ((specialRetraction k e).eq_iff.1
      (hσdef.trans (specialRetraction_gmLocalMonodromy k e σ).symm)))
  have hsG : (gmLocalMonodromy k e σ)⁻¹ * g ∈ gmGeometricSubgroup k (gmEndPoint k e) :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ hρσ) hg
  have key : r' ⟨_, hsG⟩ = 1 :=
    eq_one_of_mem_coverKernel_specialCover_inertia k e r' hr'
      (fun y hy => hN y.1 y.2 hy) ⟨_, hsG⟩ hs
  exact coe_apply_eq_of_apply_inv_mul r' hρσ hg hsG hσ (hρ σ hσ hρσ) key

end Retraction

/-- **The Katz–Gabber retraction theorem from Katz's special-cover equivalence** (Katz 1986,
(1.4.7)–(1.4.11), pp. 81–83; Laumon 1987, Théorème (2.2.2.2), p. 157):
`SpecialCoverEquivalenceStatement` implies `KatzGabberRetractionStatement`. -/
theorem katzGabberRetractionStatement_of_specialCoverEquivalence
    (h : SpecialCoverEquivalenceStatement.{u}) : KatzGabberRetractionStatement.{u} := by
  intro k _ _ e
  have := specialCover_isEquivalence k e h
  refine ⟨eq_one_of_gmLocalMonodromy_mem k e,
    ⟨specialRetraction k e, isKatzGabberRetraction_specialRetraction k e,
      eq_specialRetraction_of_isKatzGabberRetraction k e⟩, fun r hr => ?_⟩
  obtain rfl := eq_specialRetraction_of_isKatzGabberRetraction k e r hr
  exact ⟨ker_specialRetraction k e, fun r' hr' hN hρ g hg =>
    eq_specialRetraction_of_geometric k e r' hr' hN hρ g hg⟩

/-- **The reduction**, as the proposition `KatzGabberRetractionReductionStatement`. -/
theorem katzGabberRetractionReduction : KatzGabberRetractionReductionStatement.{u} :=
  katzGabberRetractionStatement_of_specialCoverEquivalence

end Langlands.Henniart.Laumon
