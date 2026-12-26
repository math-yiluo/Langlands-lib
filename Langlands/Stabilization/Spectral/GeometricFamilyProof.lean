import Langlands.Stabilization.Spectral.GeometricFamily
import Langlands.Stabilization.Spectral.InducingTargetsProof
import Langlands.Global.AdelicRadicalCharacterProof

/-! # Indexing inducing sources by rational Levi orbits -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

universe u


namespace GeometricFamily

section

variable {H : Type} [Group H] (Γ : Subgroup H)

private def orbit (L : Subgroup H) : Set (Subgroup H) :=
  {L' | ∃ g ∈ Γ, L.map (MulAut.conj g).toMonoidHom = L'}

private theorem mem_orbit (L : Subgroup H) : L ∈ orbit Γ L := by
  refine ⟨1, Γ.one_mem, ?_⟩
  have h : (MulAut.conj (1 : H)).toMonoidHom = MonoidHom.id _ := by ext; simp
  rw [h, Subgroup.map_id]

private theorem orbit_eq {L L' : Subgroup H} (h : L' ∈ orbit Γ L) :
    orbit Γ L' = orbit Γ L := by
  obtain ⟨g, hg, rfl⟩ := h
  ext J
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x * g, Γ.mul_mem hx hg, ?_⟩
    have eq : (MulAut.conj x).toMonoidHom.comp (MulAut.conj g).toMonoidHom =
        (MulAut.conj (x * g)).toMonoidHom := by
      ext y
      simp [mul_assoc]
    rw [Subgroup.map_map, eq]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x * g⁻¹, Γ.mul_mem hx (Γ.inv_mem hg), ?_⟩
    have eq : (MulAut.conj (x * g⁻¹)).toMonoidHom.comp (MulAut.conj g).toMonoidHom =
        (MulAut.conj x).toMonoidHom := by
      ext y
      simp
      group
    rw [Subgroup.map_map, eq]

end

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G

private structure Source (D : InductionData F G) where
  M : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffine M.X.left]
  [finiteType : LocallyOfFiniteType M.X.hom]
  X : InducingParabolic D M
  proper : parabolicLeviRationalImage F X.p X.l ≠ Γ

attribute [local instance] Source.affine Source.finiteType

variable {D : InductionData F G}

private def sourceOrbit (s : Source D) := orbit Γ (parabolicLeviRationalImage F s.X.p s.X.l)

private theorem radical_norm {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M) :
    parabolicUnipotentImage F X.p X.iU ≤ normOneSubgroup F G := by
  rintro _ ⟨u, rfl⟩
  apply (characterLog_eq_zero_iff F G _).mp
  change characterLog F G (map F X.U G (X.iU ≫ X.p) u) = 0
  rw [characterLog_map, characterLog_eq_zero_of_isUnipotent X.hUR.1.isUnipotent, map_zero]

end GeometricFamily

attribute [local instance] GeometricFamily.Source.affine GeometricFamily.Source.finiteType

open GeometricFamily in
/-- Choose the sources by their orbits as sets of subgroups of the adelic group.
The normalizer transport and the radical character theorem complete the family. -/
theorem geometricFamily : GeometricFamilyStatement.{u} := by
  classical
  intro F _ _ G _ _ _ A _ _ _ D B hK hθ hc hΓ
  let Γ := AdelicGroupPoints.rationalSubgroup F G
  let κ := Set.range (sourceOrbit (D := D))
  let s (k : κ) := k.property.choose
  have hs (k : κ) : sourceOrbit (s k) = k.val := k.property.choose_spec
  let X (k : κ) := (s k).X
  let target (k : κ) (i : RegularClass (leviDatum (X k) B.θ)) :=
    inducingTargets hK (X k) hθ i.val.out i.val.out.property
  refine ⟨κ, ⟨{
    geometric := hθ
    continuous := hc
    rational := hΓ
    M := fun k => (s k).M
    affine := fun k => (s k).affine
    finiteType := fun k => (s k).finiteType
    P := X
    proper := fun k => (s k).proper
    covers := ?_
    Q := fun i => (target i.1 i.2).choose
    transport := fun i => (target i.1 i.2).choose_spec.1.some
    conjugate := fun i => (target i.1 i.2).choose_spec.2
    normOne := fun k => sup_le ((LeviHeight.parabolicLeviRationalImage_le (X k)).trans
      (rationalSubgroup_le_normOneSubgroup F G)) (radical_norm (X k))
    trivial := ?_ }⟩⟩
  · intro P M _ _ _ p l hp hl hne
    obtain ⟨Y, hY⟩ := inducingSources.2 D hK p l hp hl
    have he : parabolicLeviRationalImage F Y.p Y.l = parabolicLeviRationalImage F p l := by
      unfold parabolicLeviRationalImage
      rw [hY]
    let y : Source D := { M := M, X := Y, proper := he.symm ▸ hne }
    let k : κ := ⟨sourceOrbit y, y, rfl⟩
    have hk : k.val = orbit Γ (parabolicLeviRationalImage F p l) := congrArg (orbit Γ) he
    refine ⟨k, ?_, ?_⟩
    · change parabolicLeviRationalImage F (X k).p (X k).l ∈ orbit Γ _
      rw [← hk, ← hs]
      exact mem_orbit Γ _
    · intro k' hk'
      apply Subtype.ext
      exact (hs k').symm.trans ((orbit_eq Γ hk').trans hk.symm)
  · intro k
    let Y := X k
    have hr := (adelicRadicalCharacter F G Y.P Y.U Y.p Y.iU B.ω D.hG
      Y.r.isCompatible.parabolic Y.hUR hc).1
    have ht : (leviDatum Y B.θ).MF ⊔ (leviDatum Y B.θ).UP ≤ B.ω.ker := by
      apply sup_le
      · exact (LeviHeight.parabolicLeviRationalImage_le Y).trans (fun {x} hx => hΓ x hx)
      · rintro _ ⟨u, rfl⟩
        exact hr u
    exact fun _ hx => ht hx

end Langlands.Stabilization.Spectral
