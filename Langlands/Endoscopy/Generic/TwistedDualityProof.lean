import Langlands.Endoscopy.Generic.TwistedDuality
import Langlands.Endoscopy.Tempered.AdaptedLatticeProof

/-! # Splitting the moving lattice and its bracket character -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation Tempered
namespace TwistedDuality

private theorem axis {F V E : Type} [NontriviallyNormedField F] [CharZero F]
    [NormedAddCommGroup V] [NormedSpace F V] [NormedAddCommGroup E]
    (i : V →+ E) (p : E → V) (hi : Continuous i) (hp : Continuous p) (hpi : Function.LeftInverse p i)
    (L : AddSubgroup E) (ho : IsOpen (L : Set E)) (hc : IsCompact (L : Set E))
    (hL : ∀ m ∈ L, i (p m) ∈ L) :
    ∃ A : AddSubgroup V, IsOpen (A : Set V) ∧ IsCompact (A : Set V) ∧
      ∀ x, x ∈ A ↔ i (x + x) ∈ L := by
  let A := L.comap (i + i)
  have ha (x : V) : x ∈ A ↔ i (x+x) ∈ L := by rw [map_add]; rfl
  have heq : (A : Set V) = (fun m => (2 : F)⁻¹ • p m) '' (L : Set E) := by
    ext x
    rw [SetLike.mem_coe, ha]
    constructor
    · intro h
      refine ⟨_, h, ?_⟩
      change (2 : F)⁻¹ • p (i (x+x)) = x
      rw [hpi (x+x), ← two_smul F, inv_smul_smul₀ two_ne_zero]
    · rintro ⟨m, hm, rfl⟩
      rw [← add_smul, ← two_mul, mul_inv_cancel₀ two_ne_zero, one_smul]
      exact hL m hm
  refine ⟨A, ho.preimage (hi.add hi), ?_, ha⟩
  rw [heq]
  exact hc.image (continuous_const.smul hp)

private theorem moving {F X Y T : Type} [NontriviallyNormedField F] [CharZero F]
    [NormedAddCommGroup X] [NormedSpace F X] [NormedAddCommGroup Y] [NormedSpace F Y]
    [AddCommGroup T] (L : AddSubgroup (X × Y)) (Z : AddSubgroup T)
    (ho : IsOpen (L : Set (X × Y))) (hc : IsCompact (L : Set (X × Y)))
    (hL : ∀ m ∈ L, (m.1,0) ∈ L) :
    let D := (AddMonoidHom.id (X × Y) + AddMonoidHom.id (X × Y)).prodMap (AddMonoidHom.id T)
    ∃ (A : AddSubgroup X) (B : AddSubgroup Y),
      IsOpen (A : Set X) ∧ IsCompact (A : Set X) ∧ IsOpen (B : Set Y) ∧ IsCompact (B : Set Y) ∧
      ((A.prod B).prod Z).map D = L.prod Z := by
  intro D
  have hL' (m : X × Y) (hm : m ∈ L) : (0,m.2) ∈ L := by
    rw [show ((0 : X),m.2) = m - (m.1,0) by ext <;> simp]
    exact L.sub_mem hm (hL m hm)
  obtain ⟨A, ha, hcA, hA⟩ := axis (F := F) (AddMonoidHom.inl X Y) Prod.fst
    (continuous_id.prodMk continuous_const) continuous_fst (fun _ => rfl) L ho hc hL
  obtain ⟨B, hb, hcB, hB⟩ := axis (F := F) (AddMonoidHom.inr X Y) Prod.snd
    (continuous_const.prodMk continuous_id) continuous_snd (fun _ => rfl) L ho hc hL'
  refine ⟨A, B, ha, hcA, hb, hcB, ?_⟩
  ext ⟨⟨x,y⟩,v⟩
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨⟨⟨a,b⟩,w⟩, ⟨⟨ha,hb⟩,hw⟩, he⟩
    rw [← he]
    refine ⟨?_, hw⟩
    have h : (a+a,0) + (0,b+b) ∈ L := L.add_mem ((hA a).mp ha) ((hB b).mp hb)
    change (a+a,b+b) ∈ L
    simpa using h
  · rintro ⟨hxy,hv⟩
    let a := (2 : F)⁻¹ • x
    let b := (2 : F)⁻¹ • y
    have hx : a+a = x := by rw [← two_smul F]; exact smul_inv_smul₀ two_ne_zero _
    have hy : b+b = y := by rw [← two_smul F]; exact smul_inv_smul₀ two_ne_zero _
    refine ⟨((a,b),v), ⟨⟨(hA _).mpr ?_, (hB _).mpr ?_⟩,hv⟩, ?_⟩
    · rw [hx]; exact hL (x,y) hxy
    · rw [hy]; exact hL' (x,y) hxy
    · change ((a+a,b+b),v) = ((x,y),v)
      rw [hx, hy]

private theorem prod_sup {P T : Type} [AddCommGroup P] [AddCommGroup T]
    {L R : AddSubgroup P} {Z S : AddSubgroup T} {m : P} {v : T} :
    (m,v) ∈ L.prod Z ⊔ R.prod S ↔ m ∈ L ⊔ R ∧ v ∈ Z ⊔ S := by
  simp only [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,⟨c,d⟩,⟨hc,hd⟩,he⟩
    exact ⟨⟨a,ha,c,hc,congrArg Prod.fst he⟩, ⟨b,hb,d,hd,congrArg Prod.snd he⟩⟩
  · rintro ⟨⟨a,ha,c,hc,rfl⟩,⟨b,hb,d,hd,rfl⟩⟩
    exact ⟨(a,b),⟨ha,hb⟩,(c,d),⟨hc,hd⟩,rfl⟩

private theorem neg_one {F : Type} [Field F] [TopologicalSpace F]
    (ψ : UnitaryAdditiveCharacter F) (a : F) : ψ.complex (-a) = 1 ↔ ψ.complex a = 1 := by
  have h := ψ.complex.map_add_eq_mul a (-a)
  rw [add_neg_cancel, AddChar.map_zero_eq_one] at h
  constructor
  · intro he
    rwa [he, mul_one, eq_comm] at h
  · intro he
    rwa [he, one_mul, eq_comm] at h

private theorem phase {F P T : Type} [Field F] [TopologicalSpace F]
    [AddCommGroup P] [Module F P] [AddCommGroup T] [Module F T]
    (ψ : UnitaryAdditiveCharacter F) {γ : LinearMap.BilinForm F P} (hs : γ.IsSymm)
    {β : LinearMap.BilinForm F T} (hs' : β.IsSymm)
    (d : P →ₗ[F] P) (d' : T →ₗ[F] T) (t : Fˣ) (z : T)
    (β₀ : LinearMap.BilinForm F (P × T)) (b : P × T →+ P × T →+ P × T)
    (hb : ∀ p u, β₀ (0,z) (b p u) = γ (d p.1) u.1 + β (d' p.2) u.2)
    (p u : P × T) :
    inversePhase ψ β₀ (0,z) t (b p (t • u)) = 1 ↔
      pairingCharacter ψ γ u.1 (t⁻¹ • d p.1) * pairingCharacter ψ β u.2 (t⁻¹ • d' p.2) = 1 := by
  rw [Units.ext_iff]
  change ψ.complex (β₀ (-((t ^ 2)⁻¹ • (0,z))) (b p (t • u))) = 1 ↔ _
  rw [map_neg, LinearMap.neg_apply, neg_one, Units.smul_def, LinearMap.map_smul₂, hb]
  change ψ.complex ((_ : F) • (γ (d p.1) (t • u.1) + β (d' p.2) (t • u.2))) = 1 ↔ _
  rw [smul_add, ψ.complex.map_add_eq_mul, pairingCharacter, pairingCharacter,
    hs.eq u.1, hs'.eq u.2]
  simp only [Units.smul_def, LinearMap.map_smul, LinearMap.smul_apply, smul_smul,
    ← Units.val_mul, show (t ^ 2)⁻¹ * t = t⁻¹ by group]

private theorem tests {P T : Type} [AddCommGroup P] [AddCommGroup T]
    (L : AddSubgroup P) (Z : AddSubgroup T) (f : P → ℂ) (g : T → ℂ)
    (hf : f 0 = 1) (hg : g 0 = 1) :
    (∀ u ∈ L.prod Z, f u.1 * g u.2 = 1) ↔ (∀ m ∈ L, f m = 1) ∧ ∀ v ∈ Z, g v = 1 := by
  constructor
  · intro h
    exact ⟨fun m hm => by simpa only [hg, mul_one] using h (m,0) ⟨hm,Z.zero_mem⟩,
      fun v hv => by simpa only [hf, one_mul] using h (0,v) ⟨L.zero_mem,hv⟩⟩
  · rintro ⟨h,h'⟩ u hu
    rw [h _ hu.1, h' _ hu.2, one_mul]

end TwistedDuality

open TwistedDuality in
set_option maxHeartbeats 1100000 in
theorem twistedDuality : TwistedDualityStatement := by
  intro F _ _ _ _ ψ X Y T _ _ _ _ _ _ _ _ _ _ _ γ hs hn β hs' hn' d d' q hβ R R' D
    hsk hpol hqq hsk' hpol'
  let π : (X × Y) →L[F] (X × Y) := (ContinuousLinearMap.fst F X Y).prod 0
  have hπ (m y : X × Y) : γ (d (π m)) y = γ (d m) (y - π y) := by
    rw [show y - π y = (0,y.2) by ext <;> simp [π]]
    exact hpol m y
  obtain ⟨L, ho, hc, hL⟩ := adaptedLattice ψ hs hn d π (fun _ => rfl) hsk hπ
  obtain ⟨Z, hoZ, hcZ, hZ⟩ := adaptedLattice ψ hs' hn' d' q hqq hsk' hpol'
  have hproj (m : X × Y) (hm : m ∈ L) : (m.1,0) ∈ L := by
    have hm' : m ∈ scaledSubgroup L (1 : Fˣ) := by
      change (1 : Fˣ)⁻¹ • m ∈ L
      simpa
    have h := (hL 1).1 m hm'
    change (1 : Fˣ)⁻¹ • (m.1,0) ∈ L at h
    simpa using h
  obtain ⟨A,B,ha,hac,hb,hbc,hD⟩ := moving (F := F) L Z ho hc hproj
  refine ⟨A,B,Z,ha,hac,hb,hbc,hoZ,hcZ,?_⟩
  intro t N H
  have hN : N = (scaledSubgroup L t).prod H := by
    unfold N D
    rw [hD]
    rfl
  obtain ⟨hπL, hmd, _⟩ := hL t
  obtain ⟨hqZ, hvd, hv⟩ := hZ t
  rw [hN]
  refine ⟨fun p hp => ⟨hπL _ hp.1, hqZ _ hp.2⟩, hqZ, hvd, ?_⟩
  intro z b' hb'
  refine ⟨hv z b' hb', ?_⟩
  rintro β₀ b hsplit ⟨m,v⟩
  let hγ := isSelfDualBicharacter_pairingCharacter ψ hs hn
  rw [prod_sup, ← hmd, ← hvd]
  change _ ↔ t⁻¹ • d m ∈ hγ.annihilator (L : Set (X × Y)) ∧
    t⁻¹ • d' v ∈ hβ.annihilator (Z : Set T)
  rw [hγ.mem_annihilator, hβ.mem_annihilator]
  let f := fun y => pairingCharacter ψ γ y (t⁻¹ • d m)
  let g := fun w => pairingCharacter ψ β w (t⁻¹ • d' v)
  have hf : f 0 = 1 := by simp [f]
  have hg : g 0 = 1 := by simp [g]
  refine Iff.trans ?_ (tests L Z f g hf hg)
  have he := phase ψ hs hs' d d' t z β₀ b hsplit (m,v)
  constructor
  · intro h u hu
    apply (he u).mp
    apply h
    change t⁻¹ • t • u ∈ L.prod Z
    rwa [inv_smul_smul]
  · intro h u hu
    have hh := (he _).mpr (h (t⁻¹ • u) hu)
    rwa [smul_inv_smul] at hh

end Langlands.Endoscopy.Generic
