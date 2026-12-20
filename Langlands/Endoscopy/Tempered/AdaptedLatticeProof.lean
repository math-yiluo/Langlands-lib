import Langlands.Endoscopy.Tempered.AdaptedLatticeStatement
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Langlands.HarmonicAnalysis.Bicharacter.CompactOpenDuality

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter

universe f y
namespace AdaptedLattice
variable {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y : Type y} [AddCommGroup Y] [Module F Y]
  [FiniteDimensional F Y] [TopologicalSpace Y] [IsModuleTopology F Y]
  {ψ : UnitaryAdditiveCharacter F} {β : LinearMap.BilinForm F Y}

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem neg_one (a : F) : ψ.complex (-a) = 1 ↔ ψ.complex a = 1 := by
  have h := ψ.complex.map_add_eq_mul a (-a)
  rw [add_neg_cancel, AddChar.map_zero_eq_one] at h
  constructor
  · intro he
    rwa [he, mul_one, eq_comm] at h
  · intro he
    rwa [he, one_mul, eq_comm] at h

private theorem self_polar (hs : β.IsSymm) (hB : IsSelfDualBicharacter (pairingCharacter ψ β))
    (d : Y →ₗ[F] Y) (q : Y →L[F] Y) (hq : ∀ m, q (q m) = q m)
    (ha : ∀ m y, β (d m) y = -β (d y) m)
    (hc : ∀ m y, β (d (q m)) y = β (d m) (y - q y)) :
    ∃ S : AddSubgroup Y, IsOpen (S : Set Y) ∧ (∀ m ∈ S, q m ∈ S) ∧
      ∀ m, d m ∈ hB.annihilator (S : Set Y) ↔ m ∈ S := by
  let _ := IsModuleTopology.isTopologicalAddGroup F Y
  let _ := compactOpenExhaustion_of_finiteDimensional F Y
  obtain ⟨K,hK,hKo,_⟩ := CompactOpenExhaustion.exists_superset (∅ : Set Y) isCompact_empty
  let A := (hB.annihilator (q '' (K : Set Y))).comap d.toAddMonoidHom
  let S := A ⊓ (hB.annihilator (A : Set Y)).comap (d.comp q.toLinearMap).toAddMonoidHom
  have ann (U : Set Y) (x : Y) : d x ∈ hB.annihilator U ↔ ∀ y ∈ U, ψ.complex (β (d x) y) = 1 := by
    rw [hB.mem_annihilator]
    simp only [pairingCharacter, hs.eq (d x)]
  have memA (x : Y) : x ∈ A ↔ ∀ y ∈ K, ψ.complex (β (d x) (q y)) = 1 := by
    change d x ∈ hB.annihilator (q '' (K : Set Y)) ↔ _
    rw [ann, Set.forall_mem_image]
    rfl
  have memS (x : Y) : x ∈ S ↔ x ∈ A ∧ ∀ y ∈ A, ψ.complex (β (d (q x)) y) = 1 := by
    change x ∈ A ∧ d (q x) ∈ hB.annihilator (A : Set Y) ↔ _
    rw [ann]
    rfl
  have qa (x : Y) : q x ∈ A := by
    apply (memA _).mpr
    intro y _
    rw [hc, hq, sub_self, map_zero, AddChar.map_zero_eq_one]
  have kq (x : Y) (hx : x ∈ K) (y : Y) (hy : y ∈ A) : ψ.complex (β (d (q x)) y) = 1 := by
    rw [ha, neg_one]
    exact (memA y).mp hy x hx
  have qa' (x : Y) (hx : x ∈ A) : x - q x ∈ S := by
    refine (memS _).mpr ⟨A.sub_mem hx (qa x), ?_⟩
    intro y _
    rw [map_sub, hq, sub_self, map_zero, map_zero, LinearMap.zero_apply, AddChar.map_zero_eq_one]
  refine ⟨S, ?_, ?_, ?_⟩
  · have ho : IsOpen (A : Set Y) :=
      (hB.isOpen_annihilator (hK.image q.continuous)).preimage (continuous_of_linearMap' d)
    apply AddSubgroup.isOpen_of_mem_nhds (g := 0)
    exact mem_of_superset (inter_mem (ho.mem_nhds A.zero_mem) (hKo.mem_nhds K.zero_mem))
      fun x hx => (memS x).mpr ⟨hx.1, kq x hx.2⟩
  · intro m hm
    exact (memS _).mpr ⟨qa m, by rw [hq]; exact ((memS _).mp hm).2⟩
  · intro m
    rw [ann]
    constructor
    · intro h
      refine (memS _).mpr ⟨(memA _).mpr fun y hy => h (q y) ?_, ?_⟩
      · exact (memS _).mpr ⟨qa y, by rw [hq]; exact kq y hy⟩
      · intro y hy
        rw [hc]
        exact h _ (qa' y hy)
    · intro hm y hy
      obtain ⟨hm₁,hm₂⟩ := (memS _).mp hm
      obtain ⟨hy₁,hy₂⟩ := (memS _).mp hy
      have he := hm₂ y hy₁
      rw [hc] at he
      have hf : ψ.complex (β (d m) (q y)) = 1 := by rw [ha, neg_one]; exact hy₂ m hm₁
      rw [← sub_add_cancel y (q y), map_add, AddChar.map_add_eq_mul, he, hf, one_mul]

private theorem compact_part (hs : β.IsSymm) (hB : IsSelfDualBicharacter (pairingCharacter ψ β))
    (d : Y →ₗ[F] Y) (q : Y →L[F] Y) (hq : ∀ m, q (q m) = q m)
    (ha : ∀ m y, β (d m) y = -β (d y) m)
    (S : AddSubgroup Y) (ho : IsOpen (S : Set Y)) (hqS : ∀ m ∈ S, q m ∈ S)
    (hS : ∀ m, d m ∈ hB.annihilator (S : Set Y) ↔ m ∈ S) :
    ∃ L : AddSubgroup Y, IsOpen (L : Set Y) ∧ IsCompact (L : Set Y) ∧
      (∀ m ∈ L, q m ∈ L) ∧ ∀ m, d m ∈ hB.annihilator (L : Set Y) ↔
        m ∈ L ⊔ (LinearMap.ker d).toAddSubgroup := by
  let _ := IsModuleTopology.isTopologicalAddGroup F Y
  let _ := compactOpenExhaustion_of_finiteDimensional F Y
  obtain ⟨r,hr⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨s,hs'⟩ := (LinearMap.range d).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (LinearMap.range d).subtype_injective)
  let c := r.comp s
  have hc (y : Y) : d (c (d y)) = d y := by
    have h1 : s (d y) = d.rangeRestrict y := LinearMap.congr_fun hs' (d.rangeRestrict y)
    change d (r (s (d y))) = _
    rw [h1]
    exact congrArg Subtype.val (LinearMap.congr_fun hr (d.rangeRestrict y))
  obtain ⟨U,hUc,hUo,hUS⟩ := CompactOpenExhaustion.exists_subset _ (ho.mem_nhds S.zero_mem)
  let B : Set Y := c '' (hB.annihilator (U : Set Y) : Set Y)
  have hcB : IsCompact B := (hB.isCompact_annihilator_compactOpen U hUo hUc).image
    (continuous_of_linearMap' c)
  obtain ⟨M,hMc,hMo,hM⟩ := CompactOpenExhaustion.exists_superset _
    (hcB.union (hcB.image q.continuous))
  let L := S ⊓ (M ⊓ M.comap q.toLinearMap.toAddMonoidHom)
  have hLo : IsOpen (L : Set Y) := ho.inter (hMo.inter (hMo.preimage q.continuous))
  have hcL (x : Y) (hx : x ∈ S) : c (d x) ∈ L := by
    have hd := (hS x).mpr hx
    have hb : c (d x) ∈ B := ⟨d x, fun y hy => hd y (hUS hy), rfl⟩
    refine ⟨(hS _).mp (by rwa [hc]), hM (Or.inl hb), hM (Or.inr ?_)⟩
    exact ⟨_,hb,rfl⟩
  refine ⟨L, hLo, hMc.of_isClosed_subset (L.isClosed_of_isOpen hLo) (fun x hx => hx.2.1),
    fun m hm => ⟨hqS m hm.1, hm.2.2, ?_⟩, ?_⟩
  · change q (q m) ∈ M
    rw [hq]
    exact hm.2.2
  · intro m
    constructor
    · intro hm
      have hmS : m ∈ S := by
        apply (hS _).mp
        intro y hy
        have he : β y (d m) = β (c (d y)) (d m) := by
          rw [hs.eq y, hs.eq (c (d y)), ha m y, ha m (c (d y)), hc]
        rw [pairingCharacter, he]
        exact hm _ (hcL y hy)
      refine AddSubgroup.mem_sup.mpr ⟨_, hcL m hmS, m - c (d m), ?_, add_sub_cancel _ _⟩
      change d (m - c (d m)) = 0
      rw [map_sub, hc, sub_self]
    · intro hm
      obtain ⟨x,hx,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hm
      change d z = 0 at hz
      rw [map_add, hz, add_zero]
      exact fun y hy => (hS x).mpr hx.1 y hy.1

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F Y]
  [IsModuleTopology F Y] [TopologicalSpace F] [TopologicalSpace Y] in
private theorem scale_kernel (d : Y →ₗ[F] Y) (t : Fˣ) (L : AddSubgroup Y) (m : Y) :
    t⁻¹ • m ∈ L ⊔ (LinearMap.ker d).toAddSubgroup ↔
      m ∈ scaledSubgroup L t ⊔ (LinearMap.ker d).toAddSubgroup := by
  rw [AddSubgroup.mem_sup, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨l,hl,z,hz,e⟩
    refine ⟨t • l, ?_, t • z, ?_, ?_⟩
    · change t⁻¹ • t • l ∈ L
      rwa [inv_smul_smul]
    · change d z = 0 at hz
      change d (t • z) = 0
      rw [Units.smul_def, map_smul, hz, smul_zero]
    · rw [← smul_add, e, smul_inv_smul]
  · rintro ⟨l,hl,z,hz,rfl⟩
    refine ⟨t⁻¹ • l, hl, t⁻¹ • z, ?_, (smul_add _ _ _).symm⟩
    change d z = 0 at hz
    change d (t⁻¹ • z) = 0
    rw [Units.smul_def, map_smul, hz, smul_zero]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F Y]
  [IsModuleTopology F Y] in
private theorem phase (hs : β.IsSymm) (hB : IsSelfDualBicharacter (pairingCharacter ψ β))
    (d : Y →ₗ[F] Y) (L : AddSubgroup Y) (t : Fˣ)
    (x : Y) (b : Y →+ Y →+ Y) (hb : ∀ m y, β (d m) y = β x (b m y)) (m : Y) :
    (∀ y ∈ scaledSubgroup L t, Circle.toUnits (ψ (β (-((t ^ 2)⁻¹ • x)) (b m y))) = 1) ↔
      d m ∈ scaledSubgroup (hB.annihilator (L : Set Y)) t := by
  have he (z : Y) : Circle.toUnits (ψ (β (-((t ^ 2)⁻¹ • x)) (b m (t • z)))) = 1 ↔
      pairingCharacter ψ β z (t⁻¹ • d m) = 1 := by
    rw [Units.ext_iff]
    change ψ.complex (β (-((t ^ 2)⁻¹ • x)) (b m (t • z))) = 1 ↔ _
    rw [map_neg, LinearMap.neg_apply, neg_one, Units.smul_def, LinearMap.map_smul₂,
      ← hb, Units.smul_def, LinearMap.map_smul, smul_smul, ← Units.val_mul,
      show (t ^ 2)⁻¹ * t = t⁻¹ by group, pairingCharacter, hs.eq z,
      Units.smul_def, LinearMap.map_smul₂]
  change _ ↔ t⁻¹ • d m ∈ hB.annihilator (L : Set Y)
  rw [hB.mem_annihilator]
  constructor
  · intro h z hz
    exact (he z).mp (h _ (show t⁻¹ • t • z ∈ L by rwa [inv_smul_smul]))
  · intro h y hy
    have hh := (he _).mpr (h _ hy)
    rwa [smul_inv_smul] at hh

end AdaptedLattice

/-- A compact open subgroup adapted simultaneously to the two isotropic
directions, the orbit form and the inverse character at every scale. -/
theorem adaptedLattice : AdaptedLatticeStatement.{f,y} := by
  intro F _ _ _ _ ψ Y _ _ _ _ _ β hs hn d q hq ha hc hB Z
  obtain ⟨S,ho,hqS,hS⟩ := AdaptedLattice.self_polar hs hB d q hq ha hc
  obtain ⟨L,hLo,hLc,hqL,hL⟩ := AdaptedLattice.compact_part hs hB d q hq ha S ho hqS hS
  refine ⟨L,hLo,hLc,?_⟩
  intro t N
  have hd (m : Y) : d m ∈ scaledSubgroup (hB.annihilator (L : Set Y)) t ↔ m ∈ N ⊔ Z := by
    change t⁻¹ • d m ∈ hB.annihilator (L : Set Y) ↔ _
    rw [show t⁻¹ • d m = d (t⁻¹ • m) by simp only [Units.smul_def, map_smul], hL]
    exact AdaptedLattice.scale_kernel d t L m
  refine ⟨?_, hd, fun x b hb m => (AdaptedLattice.phase hs hB d L t x b hb m).trans (hd m)⟩
  intro m hm
  change t⁻¹ • q m ∈ L
  rw [show t⁻¹ • q m = q (t⁻¹ • m) by simp only [Units.smul_def, map_smul]]
  exact hqL _ hm

end Langlands.Endoscopy.Tempered
