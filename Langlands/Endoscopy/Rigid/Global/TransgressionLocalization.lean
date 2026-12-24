import Langlands.Endoscopy.Rigid.Global.Transgression
import Langlands.Endoscopy.Rigid.Global.Localization
import Langlands.Endoscopy.Rigid.Global.LocalFactorSet

/-! # Transgression and localization

The difference between a mapped local section and the global section on the
local Galois group compares the two evaluated factor sets in Kaletha,
*Global rigid inner forms*, §3.6.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois NumberField

universe u w t

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsGalois k K]
  {A : Type w} [CommGroup A] [MulDistribMulAction Gal(K/k) A] {D : Subgroup A}
  {W : UExtension k K}

/-- Evaluate the factor set of a continuous local section. -/
def LocalSection.push (s : LocalSection W) (g : Rigid.InvariantHom k K D) :
    discreteCocycles Gal(K/k) A :=
  ⟨fun x => g.val (s.factorSet x),
    (Transgression.IsAlgebraicHom.isLocallyConstant g.property.1).comp_continuous
      s.continuous_factorSet, by simp only [s.factorSet.normalized, map_one],
    fun σ τ υ => by
      have h := congrArg g.val (s.factorSet.cocycle σ τ υ)
      rw [map_mul, map_mul, g.property.2.2] at h
      exact h⟩

/-- Local transgression with the left cocycle convention. -/
def localTransgression (W : UExtension k K) (g : Rigid.InvariantHom k K D) :
    DiscreteH2 Gal(K/k) A := DiscreteH2.mk ((LocalSection.ofExtension W).push g)

theorem localTransgression_eq (s : LocalSection W) (g : Rigid.InvariantHom k K D) :
    localTransgression W g = DiscreteH2.mk (s.push g) := by
  let b := LocalSection.ofExtension W
  apply (DiscreteH2.mk_eq_iff (b.push g) (s.push g)).mpr
  refine ⟨fun σ => g.val (b.change s σ),
    (Transgression.IsAlgebraicHom.isLocallyConstant g.property.1).comp_continuous
      (b.continuous_change s), fun σ τ => ?_⟩
  have h := congrArg g.val (b.change_spec s σ τ)
  rw [map_mul, map_mul, map_mul, g.property.2.2] at h
  exact h

end

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {v : Place F} {E : PExtension ι}
  {W : UExtension (Completion v) (AlgebraicClosure (Completion v))}
  {G : Type w} [CommGroup G] [MulDistribMulAction Gal(AlgebraicClosure F/F) G]
  {Z : Subgroup G} {H : Type t} [CommGroup H]
  [MulDistribMulAction Gal(AlgebraicClosure (Completion v)/Completion v) H] {D : Subgroup H}
  (L : LocalizingMap v E W)

local notation "Δ" => Gal(AlgebraicClosure (Completion v)/Completion v)

/-- Comparison of the local factor set in the global band with the restricted
factor set. The cochain is the band coordinate of the mapped section. -/
theorem LocalizingMap.factorSet_eq (a : GlobalSection E) (s : LocalSection W) (σ τ : Δ) :
    geometricLocalization ι v (s.factorSet (σ, τ)) * a.coord (L.map (s.s (σ * τ))) =
      a.coord (L.map (s.s σ)) * (decomp ι v σ • a.coord (L.map (s.s τ))) *
        a.factorSet.val (decomp ι v σ, decomp ι v τ) := by
  have h := a.coord_mul (L.map (s.s σ)) (L.map (s.s τ))
  rw [L.proj_map, L.proj_map, s.proj, s.proj] at h
  refine Eq.trans ?_ h
  apply E.injective_incl
  rw [map_mul, ← L.map_incl, s.incl_factorSet, a.incl_coord, a.incl_coord,
    map_mul E.proj, L.proj_map, L.proj_map, L.proj_map, s.proj, s.proj, s.proj,
    map_mul (decomp ι v), map_mul L.map, map_mul L.map, map_inv]
  group

include L in
/-- The square on the transgression maps commutes for every lift of the local
Galois map and every compatible coefficient homomorphism. -/
theorem localization_transgression (f : CoefficientMap ι v Z D) (φ : InvariantHom ι Z) :
    DiscreteH2.map (decomp ι v) f.map f.map_smul (transgression E φ) =
      localTransgression W (localizeInvariantHom f φ) := by
  let a := GlobalSection.ofExtension E
  let s := LocalSection.ofExtension W
  rw [transgression_eq E a, DiscreteH2.map_mk, localTransgression_eq s, eq_comm,
    DiscreteH2.mk_eq_iff]
  refine ⟨fun σ => f.map (φ.val (a.coord (L.map (s.s σ)))),
    (φ.property.1.comp_continuous (a.continuous_coord.comp
      (L.map.continuous.comp s.continuous))).comp f.map, fun σ τ => ?_⟩
  have h := congrArg φ.val (L.factorSet_eq a s σ τ)
  rw [map_mul, map_mul, map_mul, φ.property.2.2] at h
  have h' := congrArg f.map h
  rw [map_mul, map_mul, map_mul, f.map_smul] at h'
  exact h'

end Langlands.Endoscopy.Rigid.Global
