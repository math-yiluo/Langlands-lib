import Langlands.Representation.RealReductive.IwasawaCoordinatesExist
import Langlands.Representation.RealReductive.SphericalXiCoordinates

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open private mem_of_centralizes_maximalAbelian from
  Langlands.Representation.RealReductive.IwasawaLieAlgebra
open private nilpotentAd from Langlands.Representation.RealReductive.SphericalFunction

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {R : RealReductiveGroup A G} {S : RealReductiveGroup A H}

private theorem transport_iwasawaNilpotentSpace (E : S.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra)
    (X : S.lieAlgebra) :
    (S.iwasawaNilpotentSpace X).map E.toLinearEquiv.toLinearMap =
      R.iwasawaNilpotentSpace (E X) := by
  unfold iwasawaNilpotentSpace
  rw [Submodule.map_iSup]
  refine iSup_congr fun t => ?_
  ext Y
  have hsurj : Function.Surjective E := E.surjective
  have hinj : Function.Injective E := E.injective
  obtain ⟨Y, rfl⟩ := hsurj Y
  have hmem (p : Submodule ℝ S.lieAlgebra) : E Y ∈ p.map E.toLinearEquiv.toLinearMap ↔ Y ∈ p := by
    constructor
    · rintro ⟨Z, hZ, he⟩
      exact hinj he ▸ hZ
    · exact fun h => ⟨Y, h, rfl⟩
  rw [hmem]
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff,
    LieAlgebra.ad_apply, LieAlgebra.ad_apply, ← E.map_lie, ← map_smul E, hinj.eq_iff]

/-- Pull back the split subalgebra through the change of Lie algebra coordinates. -/
noncomputable def pullbackIwasawaSplit (d : R.IwasawaCoordinates)
    (E : S.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra) : LieSubalgebra ℝ S.lieAlgebra :=
  d.split.comap E.toLieHom

/-- Transport the Iwasawa weight across a homomorphism inducing a Lie
algebra equivalence preserving the Cartan decomposition, with a compact shift. -/
theorem exists_iwasawaWeight_transport (d : R.IwasawaCoordinates) (ι : H →* G)
    (k : R.maximalCompact) (hK : ∀ j : S.maximalCompact, ι j ∈ R.maximalCompact)
    (E : S.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra)
    (hp : ∀ X, E X ∈ R.pSpace ↔ X ∈ S.pSpace)
    (he : ∀ X, (k : G) * ι (S.exp X) = R.exp (E X) * (k : G)) :
    ∃ e : S.IwasawaCoordinates, ∀ x : H, d.iwasawaWeight ((k : G) * ι x) = e.iwasawaWeight x := by
  have hinj : Function.Injective E := E.injective
  let a := pullbackIwasawaSplit d E
  let D : a := ⟨E.symm d.direction, by
    change E (E.symm _) ∈ d.split
    rw [E.apply_symm_apply]
    exact d.direction.property⟩
  have hD : E D = (d.direction : R.lieAlgebra) := E.apply_symm_apply _
  have hreg : S.IsRestrictedRegular a D := by
    intro Y
    refine ⟨fun h X => ?_, fun h => h D⟩
    apply hinj
    rw [E.map_lie, map_zero E]
    exact (d.isRegular _).mp (by rw [← hD, ← E.map_lie, h, map_zero E]) ⟨_, X.property⟩
  have ha : S.IsMaximalAbelianSubspace a := by
    refine ⟨⟨fun X hX => (hp X).mp (d.isMaximalAbelian.prop.1 hX), ⟨fun X Y => ?_⟩⟩, ?_⟩
    · apply Subtype.ext
      change ⁅(X : S.lieAlgebra), (Y : S.lieAlgebra)⁆ = 0
      apply hinj
      rw [E.map_lie, map_zero E]
      exact congrArg Subtype.val (d.isMaximalAbelian.prop.2.trivial
        ⟨E X, X.property⟩ ⟨E Y, Y.property⟩)
    · intro b hb hab Y hY
      change E Y ∈ d.split
      apply mem_of_centralizes_maximalAbelian R d.isMaximalAbelian ((hp Y).mpr (hb.1 hY))
      apply (d.isRegular _).mp
      have hh : ⁅(D : S.lieAlgebra), Y⁆ = 0 :=
        congrArg Subtype.val (hb.2.trivial ⟨_, hab D.property⟩ ⟨_, hY⟩)
      rw [← hD, ← E.map_lie, hh, map_zero E]
  let e := S.iwasawaCoordinatesOf a ha D hreg
  have hn : (S.iwasawaNilpotentSpace e.direction).map E.toLinearEquiv.toLinearMap =
      R.iwasawaNilpotentSpace d.direction := (transport_iwasawaNilpotentSpace E D).trans
        (congrArg R.iwasawaNilpotentSpace hD)
  let N := E.toLinearEquiv.ofSubmodules _ _ hn
  let A' (X : e.split) : d.split := ⟨E X, X.property⟩
  have hrho (X : e.split) : d.rho (A' X) = e.rho X := by
    have hc : N.conj (nilpotentAd e X) = nilpotentAd d (A' X) := by
      apply LinearMap.ext
      intro Y
      obtain ⟨Z, rfl⟩ := N.surjective Y
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.coe_coe, N.symm_apply_apply]
      apply Subtype.ext
      exact E.map_lie (X : S.lieAlgebra) (Z : S.lieAlgebra)
    simp only [IwasawaCoordinates.rho, LinearMap.smul_apply, LinearMap.comp_apply,
      smul_eq_mul, ← hc, LinearMap.trace_conj']
  refine ⟨e, fun x => ?_⟩
  obtain ⟨X, Y, j, hx⟩ := e.exists_iwasawa_factors x
  let m : R.maximalCompact := k * ⟨ι j, hK j⟩
  have hfact : (k : G) * ι x = R.exp (A' X) * R.exp (N Y) * (m : G) := by
    change (k : G) * ι x = R.exp (E X) * R.exp (E Y) * ((k : G) * ι j)
    rw [hx, map_mul, map_mul, ← mul_assoc, ← mul_assoc, he, mul_assoc _ _ (ι (S.exp (Y : S.lieAlgebra))), he]
    simp only [mul_assoc]
  rw [IwasawaCoordinates.iwasawaWeight, IwasawaCoordinates.iwasawaWeight,
    hfact, d.projection_factors, hx, e.projection_factors, hrho]

end Langlands.RealReductive.RealReductiveGroup
