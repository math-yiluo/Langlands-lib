import Langlands.Correspondence.Laumon.Slopes
import Langlands.WeilDeligne.InductionAlong

/-!
# The Swan conductor of the restriction of an induced representation (Mackey)

Let `ιH : H → G` be an injective homomorphism with image of finite index and `ιD : D → G` a
homomorphism. For a system of representatives `s` of the double cosets `ιD(D) s ιH(H)` of `G`,
Mackey's formula (Serre, *Linear Representations of Finite Groups*, §7.3, Proposition 22,
printed p. 58) decomposes the restriction to `D` of the representation induced from `H` as the
direct sum over `s` of the representations of `D` induced from the subgroups
`D_s = {d ∈ D | s⁻¹ ιD(d) s ∈ ιH(H)}`, on which `d` acts through `ιH⁻¹(s⁻¹ ιD(d) s)`.

For `D` acting on ℓ-adic representations through a group `Ω ≃ₐ[K] Ω` of a local field `K`,
Laumon's Swan conductor `s(V)` (`ladicSwan`, Laumon 1987, (2.1.2.5)) is additive in direct sums,
so the Swan conductor of the restriction is the sum of the Swan conductors of the summands
(`InducedRestrictionSwanStatement`).

## Main definitions

* `restrictInduceSubgroup ιD ιH s`: the subgroup `D_s` of `D`; it has finite index when `ιH(H)`
  has.
* `restrictInduceConj ιD ιH hιH s : D_s →* H`, `d ↦ ιH⁻¹(s⁻¹ ιD(d) s)`.
* `InducedRestrictionSwanStatement`: the Swan conductor of the restriction to `D` of an induced
  continuous ℓ-adic representation with a finite model is the sum of the Swan conductors of the
  Mackey summands.
-/

noncomputable section

open ValuativeRel
open Langlands.Ramification.Local (localWildInertia)
open Langlands.Henniart.LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)

namespace Langlands.Henniart.Laumon

section Mackey

variable {G : Type*} {D : Type*} {H : Type*} [Group G] [Group D] [Group H]

/-- The subgroup `D_s = ιD⁻¹(s ιH(H) s⁻¹)` of `D`: the `d` with `s⁻¹ ιD(d) s ∈ ιH(H)`. -/
def restrictInduceSubgroup (ιD : D →* G) (ιH : H →* G) (s : G) : Subgroup D :=
  ιH.range.comap ((MulAut.conj s⁻¹).toMonoidHom.comp ιD)

theorem mem_restrictInduceSubgroup (ιD : D →* G) (ιH : H →* G) (s : G) (d : D) :
    d ∈ restrictInduceSubgroup ιD ιH s ↔ s⁻¹ * ιD d * s ∈ ιH.range := by
  simp [restrictInduceSubgroup]

/-- `D_s` has finite index in `D` when `ιH(H)` has finite index in `G`. -/
instance finiteIndex_restrictInduceSubgroup (ιD : D →* G) (ιH : H →* G) [ιH.range.FiniteIndex]
    (s : G) : (restrictInduceSubgroup ιD ιH s).FiniteIndex :=
  inferInstanceAs (ιH.range.comap _).FiniteIndex

/-- The homomorphism `D_s →* H`, `d ↦ ιH⁻¹(s⁻¹ ιD(d) s)`, through which `D_s` acts on the
conjugate of a representation of `H`. -/
def restrictInduceConj (ιD : D →* G) (ιH : H →* G) (hιH : Function.Injective ιH) (s : G) :
    restrictInduceSubgroup ιD ιH s →* H :=
  (InductionAlong.rangeInverse ιH hιH).comp
    (((MulAut.conj s⁻¹).toMonoidHom.comp ιD).subgroupComap ιH.range)

theorem apply_restrictInduceConj (ιD : D →* G) (ιH : H →* G) (hιH : Function.Injective ιH)
    (s : G) (d : restrictInduceSubgroup ιD ιH s) :
    ιH (restrictInduceConj ιD ιH hιH s d) = s⁻¹ * ιD d * s := by
  refine (InductionAlong.apply_rangeInverse ιH hιH _).trans ?_
  change (MulAut.conj s⁻¹) (ιD d) = _
  simp

end Mackey

universe uK uΩ uG uD uH uV uT

/-- **The Swan conductor of the restriction of an induced representation.** Let `K` be a
nonarchimedean local field, `Ω` a separable closure of `K` and `ℓ` a prime invertible in the
residue field of `K`. Let `G` and `D` be topological groups and `H` a group with a topology,
`f : D → Gal(Ω/K)` a topological embedding whose image contains wild inertia, `ιD : D → G` a
continuous homomorphism and `ιH : H → G` an open embedding with image of finite index. Let `A` be
a continuous ℓ-adic representation of `H` with a finite model, and `s : T → G` a system of
representatives of the double cosets `ιD(D) s ιH(H)`: every `g ∈ G` lies in exactly one of
them. Then the Swan conductor (`ladicSwan` along `f`) of the restriction to `D` of the
representation induced along `ιH` is the sum over `t : T` of the Swan conductors of the
representations of `D` induced from `restrictInduceSubgroup ιD ιH (s t)`, acting on `A` through
`restrictInduceConj` (Mackey's formula, Serre, *Linear Representations of Finite Groups*, §7.3,
Proposition 22; additivity of `s(V)`, Laumon 1987, (2.1.2.5)). -/
def InducedRestrictionSwanStatement : Prop :=
  ∀ (K : Type uK) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (Ω : Type uΩ) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    (ℓ : ℕ) [Fact ℓ.Prime], ((ℓ : ℕ) : 𝓀[K]) ≠ 0 →
    ∀ (G : Type uG) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (D : Type uD) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
      (H : Type uH) [Group H] [TopologicalSpace H]
      (f : D →* (Ω ≃ₐ[K] Ω)), Topology.IsEmbedding f → localWildInertia K Ω ≤ f.range →
      ∀ (ιD : D →* G), Continuous ιD →
      ∀ (ιH : H →* G) (hιH : Topology.IsOpenEmbedding ιH) [ιH.range.FiniteIndex]
        (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H),
        IsLadicContinuous ℓ A → IsLadicDefinedOverFiniteExtension ℓ A →
        ∀ (T : Type uT) [Fintype T] (s : T → G),
          (∀ g : G, ∃! t : T, ∃ (d : D) (h : H), g = ιD d * s t * ιH h) →
          ladicSwan f (FiniteRepresentation.restrict ιD
              (FiniteRepresentation.induceAlong ιH hιH.injective A)) =
            ∑ t : T, ladicSwan f (FiniteRepresentation.induce (restrictInduceSubgroup ιD ιH (s t))
              (FiniteRepresentation.restrict (restrictInduceConj ιD ιH hιH.injective (s t)) A))

end Langlands.Henniart.Laumon
