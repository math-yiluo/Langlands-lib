import Langlands.Stabilization.Ordinary.Local.LocalTateTransport
import Langlands.ClassFieldTheory.Local.ClassFormationTateIsomorphismsProof

/-! # Subgroups under a local Galois identification -/

open CategoryTheory Langlands.Tate Langlands.ClassFieldTheory.Local

namespace Langlands.Stabilization.Ordinary.Local

universe u

namespace LocalTateTransport

variable {H G : Type u} [Group H] [Group G]

/-- A change of group and coefficients induces bijections on cohomology. -/
theorem bijective (d : H →* G) (hd : Function.Bijective d)
    (M : Rep.{u} IntegralScalar.{u} G) (U : Rep.{u} IntegralScalar.{u} H)
    (q : Rep.res d M ≅ U) (n : ℕ) :
    Function.Bijective (groupCohomology.map d q.hom n) := by
  let e := MulEquiv.ofBijective d hd
  let i := groupCohomology.mapIso (A := M) (B := U) e
    (Representation.equivOfIso q.symm).toLinearEquiv
    (fun g => q.inv.hom.isIntertwining' g) n
  exact i.toLinearEquiv.symm.bijective

private theorem subgroup {p : ℕ} [Fact p.Prime] (I : InvariantFamily.{u,u} p)
    (hI : I.RelativeClassFormation) (K : PadicField.{u} p) (L : Type u) [Field L]
    [Algebra K.Carrier L] [FiniteDimensional K.Carrier L] [IsGalois K.Carrier L]
    (c : relativeCohomology K.Carrier L 2)
    (hc : IsFundamentalClass K.Carrier L (I.relative K L) c)
    (P : Subgroup (L ≃ₐ[K.Carrier] L)) :
    let U := unitsRepresentation K.Carrier L
    Subsingleton (groupCohomology (Rep.res P.subtype U) 1) ∧
      Nat.card (groupCohomology (Rep.res P.subtype U) 2) = Nat.card P ∧
      AddSubgroup.zmultiples (groupCohomology.map P.subtype (𝟙 (Rep.res P.subtype U)) 2 c) =
        ⊤ := by
  let E := IntermediateField.fixedField P
  let : Algebra (Padic p) E :=
    ((algebraMap K.Carrier E).comp (algebraMap (Padic p) K.Carrier)).toAlgebra
  have : IsScalarTower (Padic p) K.Carrier E := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional (Padic p) E := FiniteDimensional.trans (Padic p) K.Carrier E
  let E' : PadicField.{u} p := PadicField.ofField E
  let : Algebra K.Carrier E'.Carrier := (inferInstance : Algebra K.Carrier E)
  let : Algebra E'.Carrier L := (inferInstance : Algebra E L)
  have : IsScalarTower (Padic p) K.Carrier E'.Carrier :=
    (inferInstance : IsScalarTower (Padic p) K.Carrier E)
  have : IsScalarTower K.Carrier E'.Carrier L := (inferInstance : IsScalarTower K.Carrier E L)
  have : FiniteDimensional K.Carrier E'.Carrier := (inferInstance : FiniteDimensional K.Carrier E)
  have : FiniteDimensional E'.Carrier L := (inferInstance : FiniteDimensional E L)
  have : IsGalois E'.Carrier L := (inferInstance : IsGalois E L)
  have he : relativeGaloisSubgroup K.Carrier E'.Carrier L = P :=
    (relativeGaloisSubgroup_intermediateField K.Carrier L E).trans
      (IntermediateField.fixingSubgroup_fixedField P)
  have h := I.relativeClassFormation_subgroupConditions hI K E' L c hc
  rw [he] at h
  exact h

private theorem transport [Fintype G] (d : H →* G) (hd : Function.Bijective d)
    (M : Rep.{u} IntegralScalar.{u} G) (U : Rep.{u} IntegralScalar.{u} H)
    (q : Rep.res d M ≅ U) (a : groupCohomology M 2)
    (h : ∀ P : Subgroup H, Subsingleton (groupCohomology (Rep.res P.subtype U) 1) ∧
      Nat.card (groupCohomology (Rep.res P.subtype U) 2) = Nat.card P ∧
      AddSubgroup.zmultiples (groupCohomology.map P.subtype (𝟙 (Rep.res P.subtype U)) 2
        (groupCohomology.map d q.hom 2 a)) = ⊤) :
    IsTateClass M a := by
  intro S
  let P := S.comap d
  let r := d.subgroupComap S
  have hr : Function.Bijective r :=
    ⟨d.subgroupComap_injective S hd.1, d.subgroupComap_surjective S hd.2⟩
  let j : Rep.res r (Rep.res S.subtype M) ≅ Rep.res P.subtype U :=
    (Rep.resFunctor P.subtype).mapIso q
  let b := groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype M)) 2 a
  let m := groupCohomology.map r j.hom 2
  have hm := bijective r hr (Rep.res S.subtype M) (Rep.res P.subtype U) j 2
  obtain ⟨h1, h2, h3⟩ := h P
  have hmap : m b = groupCohomology.map P.subtype (𝟙 (Rep.res P.subtype U)) 2
      (groupCohomology.map d q.hom 2 a) := by
    have hh : groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype M)) 2 ≫ m =
        groupCohomology.map d q.hom 2 ≫
          groupCohomology.map P.subtype (𝟙 (Rep.res P.subtype U)) 2 := by
      unfold m
      rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
      exact groupCohomology.map_congr rfl rfl 2
    exact ConcreteCategory.congr_hom hh a
  rw [← hmap] at h3
  have gen (y : groupCohomology (Rep.res S.subtype M) 2) : ∃ k : ℤ, y = k • b := by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (h3 ▸ AddSubgroup.mem_top (m y))
    exact ⟨k, hm.1 (show m y = m (k • b) by rw [map_zsmul, hk])⟩
  have htop : AddSubgroup.zmultiples b = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    obtain ⟨k, hk⟩ := gen y
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, hk.symm⟩
  refine ⟨ModuleCat.isZero_iff_subsingleton.mpr
    (bijective r hr (Rep.res S.subtype M) (Rep.res P.subtype U) j 1).1.subsingleton, ?_, gen⟩
  change addOrderOf b = Nat.card S
  rw [← Nat.card_zmultiples, htop, AddSubgroup.card_top,
    Nat.card_congr (Equiv.ofBijective _ hm), h2, Nat.card_congr (Equiv.ofBijective r hr)]

end LocalTateTransport

open LocalTateTransport in
/-- The normalized local class exists uniquely and is a Tate class in the common group. -/
theorem localTateTransport : LocalTateTransportStatement.{u} := by
  intro p _ I hI K L _ _ _ _ G _ _ d hd M q
  constructor
  · obtain ⟨c, hc, hu⟩ := (I.fundamentalClasses_of_relativeImages hI.2.1 K L).1
    have hb := bijective d hd M _ q 2
    obtain ⟨a, ha⟩ := hb.2 c
    refine ⟨a, by simpa only [ha] using hc, ?_⟩
    exact fun b hb' => hb.1 ((hu _ hb').trans ha.symm)
  · intro a ha
    exact transport d hd M _ q a (subgroup I hI K L _ ha)

end Langlands.Stabilization.Ordinary.Local
