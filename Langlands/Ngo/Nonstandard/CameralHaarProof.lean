import Langlands.Ngo.Nonstandard.CameralCharactersProof
import Langlands.Ngo.Nonstandard.HaarPointingProof
import Langlands.Ngo.Nonstandard.TorusHaarProof

/-! # Unique matching of Haar measures on corresponding cameral tori -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo.Nonstandard

universe u v i j y z

open ToralTwist

/-- Each Haar measure determines its partner uniquely. Every simultaneous chart and
any representative with multiplier prime to the residue characteristic give the same test. -/
theorem cameralHaar {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) {k : Type u} [Field k] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
    {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
    {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} {W : M.Weyl} {V : N.Weyl}
    (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r : Spec (CommRingCat.of F) ⟶ S} (c : Over.mk r ⟶ M.base.bundle)
    (J : CameralTorus W c) (K : CameralTorus V (c ≫ h.hom)) :
    CameralHaarStatement ψ g h c J K := by
  let := cameral_isAffine J
  let := cameral_isAffine K
  intro hk hab hgh hc
  obtain ⟨⟨C⟩, hcompat⟩ := cameralCharacters ψ g h c J K hk hab hgh hc
  have hp : GoodPrime ψ (ringChar 𝓀[F]) := by
    rw [residueChar_of_fieldPoint (r ≫ f) hk.1.1]
    exact hk.1
  have matchAt (E : PairedCharts g J K) := torusHaar ψ E.left.char E.right.char
    J.torus.isTorus K.torus.isTorus hp (hcompat E)
  have inChart (E : PairedCharts g J K) (mu : pointMeasure J.group) (nu : pointMeasure K.group) :
      CameralHaar ψ g J K mu nu ↔ PairedHaar ψ E.left.char E.right.char mu nu := by
    constructor
    · rintro ⟨E', hpair⟩
      have h₂ := (pairedUnits ψ k k hk).2.1
      have change := haarPointing ψ W V g h r c E'.point E.point
        E'.left.char E.left.char E'.right.char E.right.char hk.2.1 h₂ hab hgh hc E'.first E.first
        (chartAt_change E'.left E.left) (chartAt_change E'.right E.right)
      exact (change.2 mu nu).mp hpair
    · exact fun hpair => ⟨E, hpair⟩
  refine ⟨?_, ?_, ?_⟩
  · intro mu hmu
    exact (existsUnique_congr (inChart C mu)).mpr ((matchAt C).1 mu hmu)
  · intro nu hnu
    exact (existsUnique_congr fun mu => inChart C mu nu).mpr ((matchAt C).2.1 nu hnu)
  · intro E mu nu
    refine ⟨inChart E mu nu, ?_⟩
    intro n p hn hrep
    exact (inChart E mu nu).trans ((matchAt E).2.2 n p hn hrep mu nu)

end Langlands.Ngo.Nonstandard
