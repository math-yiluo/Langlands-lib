import Langlands.ClassFieldTheory.Local.Artin.ValuationCompatibility
import Langlands.ClassFieldTheory.Local.Artin.FiniteArtin
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UniverseSemilinearNaturality

/-! # Semilinear transport of arithmetic reciprocity -/

namespace Langlands.ClassFieldTheory.Local.Artin

/-- A commuting pair of ring isomorphisms transports the arithmetic Artin action
when the base isomorphism preserves the valuation order. -/
theorem arithmeticFiniteArtin_semilinear {K K' L L' : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
    [Field L] [Field L'] [Algebra K L] [Algebra K' L']
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [FiniteDimensional K' L'] [IsAbelianGalois K' L']
    (e : K ≃+* K') (f : L ≃+* L')
    (hcomm : ∀ x, f (algebraMap K L x) = algebraMap K' L' (e x))
    (he : PreservesValuationOrder e) (a : Kˣ) (z : L) :
    f (arithmeticFiniteArtin K L a z) =
      arithmeticFiniteArtin K' L' (Units.map e.toMonoidHom a) (f z) := by
  rw [arithmeticFiniteArtin_apply, arithmeticFiniteArtin_apply, ← map_inv]
  exact LocalClassFieldTheory.Universe.abelianLocalArtinMonoidHom_semilinear_action
    K K' L L' e f hcomm he.semilinear a⁻¹ z

end Langlands.ClassFieldTheory.Local.Artin
