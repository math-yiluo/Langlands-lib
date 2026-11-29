import Langlands.ClassFieldTheory.Global.FamilyGaloisOverfield

/-! # A Galois overfield for finite families over a tower of number fields

For a tower of number fields `F → E`, a finite family `L` over `F` and a finite family `M`
over `E`, `towerFamilyGaloisOverfield F E L M` is one number field, Galois over `F` and over
`E`, containing the tower and every member of both families compatibly. It applies
`familyGaloisOverfield` over `E` to `M`, then over `F` to `L` with that field adjoined. -/

noncomputable section

set_option autoImplicit false

universe u v w

namespace Langlands.ClassFieldTheory.Global

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
  {ι : Type v} (L : ι → Type u) [∀ i, Field (L i)] [∀ i, Algebra F (L i)]
  {κ : Type w} (M : κ → Type u) [∀ j, Field (M j)] [∀ j, Algebra E (M j)]

/-- A number field Galois over both bases of `F ⊆ E`, with embeddings of `L i` over
`F` and of `M j` over `E`. All embeddings respect the corresponding scalar towers. -/
structure TowerFamilyGaloisOverfield where
  carrier : Type u
  [field : Field carrier]
  [numberField : NumberField carrier]
  [algebraLower : Algebra F carrier]
  [algebraUpper : Algebra E carrier]
  [baseTower : IsScalarTower F E carrier]
  [galoisLower : IsGalois F carrier]
  [galoisUpper : IsGalois E carrier]
  [algebraLowerMember : ∀ i, Algebra (L i) carrier]
  [algebraUpperMember : ∀ j, Algebra (M j) carrier]
  [lowerTower : ∀ i, IsScalarTower F (L i) carrier]
  [upperTower : ∀ j, IsScalarTower E (M j) carrier]

attribute [instance] TowerFamilyGaloisOverfield.field TowerFamilyGaloisOverfield.numberField
  TowerFamilyGaloisOverfield.algebraLower TowerFamilyGaloisOverfield.algebraUpper
  TowerFamilyGaloisOverfield.baseTower TowerFamilyGaloisOverfield.galoisLower
  TowerFamilyGaloisOverfield.galoisUpper TowerFamilyGaloisOverfield.algebraLowerMember
  TowerFamilyGaloisOverfield.algebraUpperMember TowerFamilyGaloisOverfield.lowerTower
  TowerFamilyGaloisOverfield.upperTower

variable [NumberField F] [NumberField E] [∀ i, NumberField (L i)] [∀ j, NumberField (M j)]
  [Finite ι] [Finite κ]

/-- First take a Galois overfield `U` of the upper family over `E`. Then take a Galois
overfield over `F` for the lower family with `U` adjoined as an extra member. -/
def towerFamilyGaloisOverfield : TowerFamilyGaloisOverfield F E L M := by
  let U := familyGaloisOverfield E M
  letI : Algebra F U.carrier :=
    ((algebraMap E U.carrier).comp (algebraMap F E)).toAlgebra
  haveI : IsScalarTower F E U.carrier :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let family : Option ι → Type u
    | none => U.carrier
    | some i => L i
  letI : ∀ i, Field (family i)
    | none => inferInstanceAs (Field U.carrier)
    | some i => inferInstanceAs (Field (L i))
  letI : ∀ i, NumberField (family i)
    | none => inferInstanceAs (NumberField U.carrier)
    | some i => inferInstanceAs (NumberField (L i))
  letI : ∀ i, Algebra F (family i)
    | none => inferInstanceAs (Algebra F U.carrier)
    | some i => inferInstanceAs (Algebra F (L i))
  let N := familyGaloisOverfield F family
  letI : Algebra U.carrier N.carrier := N.algebraMember none
  haveI : IsScalarTower F U.carrier N.carrier := N.tower none
  letI : Algebra E N.carrier :=
    ((algebraMap U.carrier N.carrier).comp (algebraMap E U.carrier)).toAlgebra
  haveI : IsScalarTower E U.carrier N.carrier :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower F E N.carrier := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply F U.carrier N.carrier x,
      IsScalarTower.algebraMap_apply F E U.carrier x,
      ← IsScalarTower.algebraMap_apply E U.carrier N.carrier]
  haveI : IsGalois E N.carrier := IsGalois.tower_top_of_isGalois F E N.carrier
  letI : ∀ j, Algebra (M j) N.carrier := fun j =>
    ((algebraMap U.carrier N.carrier).comp (algebraMap (M j) U.carrier)).toAlgebra
  haveI : ∀ j, IsScalarTower E (M j) N.carrier := fun j =>
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap U.carrier N.carrier (algebraMap E U.carrier x) =
        algebraMap U.carrier N.carrier (algebraMap (M j) U.carrier (algebraMap E (M j) x))
      rw [← IsScalarTower.algebraMap_apply E (M j) U.carrier]
  exact
    { carrier := N.carrier
      algebraLowerMember := fun i => N.algebraMember (some i)
      lowerTower := fun i => N.tower (some i) }

end Langlands.ClassFieldTheory.Global
